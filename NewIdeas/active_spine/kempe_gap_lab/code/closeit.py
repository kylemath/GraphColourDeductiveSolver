# Start from ONLY the degree-5 law. Add pulled-back laws until {K_d : d<=D} is closed under every vertex-adding step.
import sys,time,numpy as np,scipy.sparse as sp
from closure import *
import closure
D=int(sys.argv[1]);lim=float(sys.argv[2]);hub6=len(sys.argv)>3
def norm(v): return v/np.abs(v).max()
def rots(d,v):
    P,ix,_=pats(d);out={}
    for i in range(d):
        for s in(1,-1):
            idx=[ix[canon(rot(p,i)[::s])] for p in P]; w=np.zeros(len(P))
            for a,b in enumerate(idx): w[b]=v[a]
            out[tuple(np.round(w,9))]=w
    return list(out.values())
F={d:[] for d in range(3,D+1)}; orb={d:[] for d in range(3,D+1)}
base={}
def prep(d):
    if d in base: return base[d]
    P,ix,m=pats(d);A=kempe(d);n=A.shape[1];Aeq=sp.vstack([A,sp.csr_matrix(np.concatenate([m,np.zeros(n-len(P))]))]).tocsr();beq=np.zeros(A.shape[0]+1);beq[-1]=1;base[d]=(len(P),n,Aeq,beq);return base[d]
def mn(d,f):
    np_,n,Aeq,beq=prep(d);pad=lambda v:np.concatenate([v,np.zeros(n-np_)])
    Aub=sp.csr_matrix(np.hstack([-np.array(F[d]),np.zeros((len(F[d]),n-np_))])) if F[d] else None
    r=linprog(pad(f),A_ub=Aub,b_ub=np.zeros(len(F[d])) if F[d] else None,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs');assert r.status==0,(d,r.message);return r.fun
def add(d,v,name):
    v=norm(v); orb[d].append((name,v)); F[d].extend(rots(d,v))
add(5,law(5),'hub5')
if hub6: add(6,law(6),'hub6')
def ops():
    for d in range(4,D+1):
        for k in range(2,d+1):
            d2=d-k+3
            if 5<=d2<=D or d2==4: yield d,d2,f'+{k}',step(d,k)
        if d-1>=5: yield d,d-1,'E',E(d,0)
        if d-2>=5: yield d,d-2,'Q',Qm(d,0)
OPS=[o for o in ops() if o[1]>=5]
t0=time.time();done=set();rnd=0;ok=False
while time.time()-t0<lim:
    rnd+=1;new=0
    for d2 in range(5,D+1):
        for j,(nm,v) in enumerate(list(orb[d2])):
            for d,dd,o,M in OPS:
                if dd!=d2: continue
                for rv in rots(d2,v):   # all placements of the law relative to the step
                    key=(d,o,tuple(np.round(rv,8)))
                    if key in done: continue
                    done.add(key); f=rv@M
                    if np.abs(f).max()<1e-9 or f.min()>=-1e-9: continue
                    if time.time()-t0>lim: break
                    if mn(d,norm(f))<-1e-7: add(d,f,nm+o); new+=1
    print(f'round {rnd}: new {new}; law types per ring',{d:len(orb[d]) for d in range(5,D+1)},'total laws',{d:len(F[d]) for d in range(5,D+1)},f'{time.time()-t0:.0f}s',flush=True)
    if not new: ok=time.time()-t0<lim; break
print('CLOSED' if ok else 'NOT CLOSED in time')
# prune redundant
if ok:
    for d in range(5,D+1):
        keep=[]
        for a in range(len(orb[d])):
            sv=F[d];F[d]=[r for b,(n,v) in enumerate(orb[d]) if b!=a and (b>a or b in keep) for r in rots(d,v)]
            if mn(d,orb[d][a][1])<-1e-7: keep.append(a)
            F[d]=sv
        F[d]=[r for a in keep for r in rots(d,orb[d][a][1])]; orb[d]=[orb[d][a] for a in keep]
        print('ring',d,'essential law types',len(keep),[n for n,_ in orb[d]][:12])
