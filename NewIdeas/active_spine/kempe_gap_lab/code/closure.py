# K_d = { n>=0 on ring colourings : Kempe block-count condition, and halving law for every hub obtained by chords / identifications }.
# Test: does adding a vertex over k consecutive ring vertices map K_d into K_{d-k+3}?  LP: minimise each law functional of the image over K_d.
import itertools,sys,time,numpy as np,scipy.sparse as sp
from scipy.optimize import linprog
from functools import lru_cache
from kempe_min import canon,ncm,words
@lru_cache(None)
def pats(d):
    P=sorted({canon(w) for w in words(d)}); mult={}
    for w in words(d): c=canon(w); mult[c]=mult.get(c,0)+1
    return P,{p:i for i,p in enumerate(P)},np.array([mult[p] for p in P],float)
def verts(w):
    v=[0]
    for a in w[:-1]: v.append(v[-1]^a)
    return v
@lru_cache(None)
def law(d):   # sum_good - 2^(3-d) sum_all, as coefficients on pattern values
    P,ix,m=pats(d); g=np.array([len(set(verts(p)))<=3 for p in P],float); return m*(g*2**(d-3)-1)
def linmap(d,d2,f):  # matrix M (d2 patterns x d patterns): (Mn)(q)=sum over f(q)
    P,ix,_=pats(d);Q,iy,_=pats(d2);M=np.zeros((len(Q),len(P)))
    for a,q in enumerate(Q):
        for w in f(q): M[a,ix[canon(w)]]+=1
    return M
rot=lambda w,i:w[i:]+w[:i]
@lru_cache(None)
def E(d,i): # to d-1: legs i,i+1 fused with third colour. q=(k,rest) -> words
    def f(q):
        k=q[0];a,b=[c for c in(1,2,3) if c!=k]; return [rot((x,y)+q[1:],d-i) for x,y in((a,b),(b,a))]
    return linmap(d,d-1,f)
@lru_cache(None)
def Qm(d,i): return linmap(d,d-2,lambda q:[rot((a,a)+q,d-i) for a in(1,2,3)])
@lru_cache(None)
def laws(d):
    out={}
    def add(v,name):
        s=np.abs(v).max()
        if s<1e-9: return
        key=tuple(np.round(v/s,9)); 
        if min(key)<0: out.setdefault(key,name)
    if d>=4: add(law(d),f'hub{d}')
    if d>=5:
        for i in range(d):
            for v,nm in laws(d-1): add(np.array(v)@E(d,i),nm+f'E{i}')
    if d>=6:
        for i in range(d):
            for v,nm in laws(d-2): add(np.array(v)@Qm(d,i),nm+f'Q{i}')
    return list(out.items())
@lru_cache(None)
def step(d,k): # new vertex x over ring vertices 0..k-1: edges legs 0..k-2 replaced by (v0x),(x v_{k-1}); ring d-k+3
    d2=d-k+3;P,ix,_=pats(d);Q,iy,_=pats(d2);M=np.zeros((len(Q),len(P)))
    for a,q in enumerate(Q):
        # q=(e0,e1,rest): colours v0=0,x=e0,v_{k-1}=e0^e1; interior path words of length k-1 with xor e0^e1 avoiding x
        t=q[0]^q[1]
        for w in itertools.product((1,2,3),repeat=k-1):
            v=0;ok=True
            for z in w[:-1]:
                v^=z
                if v==q[0]: ok=False;break
            if ok and (v^w[-1])==t: M[a,ix[canon(w+q[2:])]]+=1
    return M
@lru_cache(None)
def kempe(d): # equality system: n(w)=sum of block weights, theta=3
    P,ix,_=pats(d);rows=[];cols=[];vals=[];nr=0;ny=0
    for m in range(0,d+1):
        for A in itertools.combinations(range(d),m):
            pos=tuple(i for i in range(d) if i not in A)
            if len(pos)%2: continue
            ws={}
            for w in itertools.product((1,2),repeat=len(pos)):
                full=[3]*d
                for i,c in zip(pos,w): full[i]=c
                x=0
                for c in full:x^=c
                if x==0: ws[w]=nr+len(ws); rows.append(ws[w]);cols.append(ix[canon(tuple(full))]);vals.append(1.0)
            if not ws: continue
            loc={p:j for j,p in enumerate(pos)}
            for M in ncm(pos):
                pr=[(loc[a],loc[b]) for a,b in M]
                for ty in itertools.product((0,1),repeat=len(pr)):
                    b=[]
                    for fl in itertools.product((1,2),repeat=len(pr)):
                        w=[0]*len(pos)
                        for (a,c),t,f in zip(pr,ty,fl): w[a]=f; w[c]=f if t==0 else 3-f
                        b.append(tuple(w))
                    if b[0] in ws:
                        for w in b: rows.append(ws[w]);cols.append(len(P)+ny);vals.append(-1.0)
                        ny+=1
            nr+=len(ws)
    return sp.csr_matrix((vals,(rows,cols)),shape=(nr,len(P)+ny))
def minimise(d,f,use_laws=True):
    P,ix,m=pats(d);A=kempe(d);n=A.shape[1]; pad=lambda v:np.concatenate([v,np.zeros(n-len(P))])
    Aeq=sp.vstack([A,sp.csr_matrix(pad(m))]);beq=np.zeros(A.shape[0]+1);beq[-1]=1
    Aub=None;bub=None
    if use_laws and laws(d): Aub=sp.csr_matrix(np.array([pad(-np.array(v)) for v,_ in laws(d)]));bub=np.zeros(Aub.shape[0])
    r=linprog(pad(f),A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs'); assert r.status==0,r.message
    return r.fun,r.x[:len(P)]
if __name__=='__main__':
    # sanity on true regions: laws hold for the small disks
    print('law counts',{d:len(laws(d)) for d in range(4,8)},'Kempe-only: min hub law d=4..6',[round(minimise(d,law(d)/abs(law(d)).max(),False)[0],5) for d in(4,5,6)])
    # does the degree-(d) law follow from lower ones + Kempe?
    for d in (6,7):
        save=laws(d); low=[x for x in save if x[1]!=f'hub{d}']
        P,ix,m=pats(d);A=kempe(d);n=A.shape[1];pad=lambda v:np.concatenate([v,np.zeros(n-len(P))])
        r=linprog(pad(law(d)),A_ub=sp.csr_matrix(np.array([pad(-np.array(v)) for v,_ in low])),b_ub=np.zeros(len(low)),A_eq=sp.vstack([A,sp.csr_matrix(pad(m))]),b_eq=[0]*A.shape[0]+[1],bounds=(0,None),method='highs')
        print(f'hub law d={d} from lower laws + Kempe: min = {r.fun:.6f} ->','follows' if r.fun>-1e-7 else 'does NOT follow',flush=True)
    D=int(sys.argv[1])
    for d in range(4,D+1):
        for k in range(2,d+1):
            d2=d-k+3
            if d2>D or d2<4: continue
            t=time.time();M=step(d,k);worst=(9,None)
            for v,nm in laws(d2):
                val,x=minimise(d,np.array(v)@M)
                if val<worst[0]: worst=(val,nm)
            print(f'ring {d} --add vertex over {k}--> ring {d2}: worst law value {worst[0]:.6f} ({worst[1]})','CLOSED' if worst[0]>-1e-7 else 'FAILS',f'{time.time()-t:.0f}s',flush=True)
