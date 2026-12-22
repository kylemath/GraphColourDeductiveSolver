# Smallest nonempty Kempe-consistent set of ring patterns (abstract: no planar graph assumed).
# Patterns as edge-colour words in {0,1,2}^r with xor-sum 0, up to S3.
import itertools,sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def words(r):
    out=[]
    for w in itertools.product((1,2,3),repeat=r):
        x=0
        for a in w:x^=a
        if x==0: out.append(w)
    return out
def canon(w):
    m={};return tuple(m.setdefault(a,len(m)+1) for a in w)
def ncm(pos):
    if not pos: yield (); return
    a=pos[0]
    for j in range(1,len(pos),2):
        for A in ncm(pos[1:j]):
            for B in ncm(pos[j+1:]): yield ((a,pos[j]),)+A+B
def build(r):
    P=sorted({canon(w) for w in words(r)}); ix={p:i+1 for i,p in enumerate(P)}
    pool=IDPool(start_from=len(P)+1); cl=[]
    for p in P:
        for th in (1,2,3):
            pos=[i for i in range(r) if p[i]!=th]
            if not pos: continue
            a,b=[c for c in (1,2,3) if c!=th]; ys=[]
            for M in ncm(tuple(pos)):
                fl=set()
                for bits in itertools.product((0,1),repeat=len(M)-1):
                    q=list(p)
                    for (x,y),z in zip(M[1:],bits):
                        if z: q[x]=a+b-q[x]; q[y]=a+b-q[y]
                    fl.add(ix[canon(q)])
                y=pool.id(tuple(sorted(fl))); ys.append(y)
                cl+=[[-y,f] for f in fl]
            cl.append([-ix[p]]+sorted(set(ys)))
    return P,ix,cl,pool
def dih(p):
    r=len(p);return min(canon(q) for t in range(r) for q in (p[t:]+p[:t],(p[t:]+p[:t])[::-1]))
if __name__=='__main__':
    for r in range(3,int(sys.argv[1])+1):
        t=time.time();P,ix,cl,pool=build(r);reps=sorted({dih(p) for p in P}); tgt=2**(r-3); k=tgt; sol=None
        def find(k):
            for p in reps:
                c=CardEnc.atmost(lits=list(range(1,len(P)+1)),bound=k,top_id=pool.top,encoding=EncType.seqcounter if k<12 else EncType.totalizer)
                s=Cadical153(bootstrap_with=cl+c.clauses+[[ix[p]]])
                if s.solve():
                    m=s.get_model(); return [q for q in P if m[ix[q]-1]>0]
            return None
        a=find(tgt);b=find(tgt-1) if tgt>1 else None
        print(f'r={r}: patterns {len(P)} exists size<= {tgt}: {bool(a)}; exists size<= {tgt-1}: {b if b is None else (len(b),b)}  {time.time()-t:.1f}s',flush=True)
