# Exact version of the closure: integer laws, every check done in rational arithmetic by z3.
import sys,time,json,numpy as np,z3
from math import gcd
from closure import *
D=int(sys.argv[1]); T0=time.time()
I=lambda M:np.rint(M).astype(object).astype(int)
def prim(v):
    g=0
    for x in v:g=gcd(g,int(x))
    return tuple(int(x)//g for x in v)
def rots(d,v):
    P,ix,_=pats(d);o=set()
    for i in range(d):
        for s in(1,-1):
            w=[0]*len(P)
            for a,p in enumerate(P): w[ix[canon(rot(p,i)[::s])]]=v[a]
            o.add(tuple(w))
    return o
F={d:{} for d in range(4,D+1)}; graph={}
def add(d,v,name):
    graph[(d,prim(v))]=name
    for r in rots(d,prim(v)): F[d][r]=name
g5=np.rint(4*law(5)).astype(int); add(5,g5,'hub')
KS={}
def base(d):
    if d in KS: return KS[d]
    A=kempe(d).tocsr();P=pats(d)[0];x=[z3.Real(f'x{d}_{i}') for i in range(A.shape[1])];s=z3.SolverFor('QF_LRA')
    for v in x:s.add(v>=0)
    for i in range(A.shape[0]):
        a,b=A.indptr[i],A.indptr[i+1];s.add(z3.Sum([int(c)*x[j] for j,c in zip(A.indices[a:b],A.data[a:b])])==0)
    KS[d]=(s,x[:len(P)],set());return KS[d]
def violated(d,f):   # exact: is there n in K_d with f.n<0 ?
    s,n,inn=base(d)
    for v in F[d]:
        if v not in inn: inn.add(v);s.add(z3.Sum([c*n[i] for i,c in enumerate(v) if c])>=0)
    s.push();s.add(z3.Sum([int(c)*n[i] for i,c in enumerate(f) if c])==-1);r=s.check();s.pop();assert r!=z3.unknown;return r==z3.sat
ops=[(d,d-k+3,f'+{k}',I(step(d,k))) for d in range(4,D+1) for k in range(2,d+1) if 5<=d-k+3<=D]+[(d,d-1,'c',I(E(d,0))) for d in range(6,D+1)]
done=set();rnd=0;checks=0
while True:
    rnd+=1;new=0
    for d,d2,o,M in ops:
        for v,nm in list(F[d2].items()):
            f=prim(np.array(v)@M) if any(np.array(v)@M) else None
            if f is None or min(f)>=0 or (d,f) in done or f in F[d]: continue
            done.add((d,f));checks+=1
            if violated(d,f): add(d,f,nm+o);new+=1
    print(f'round {rnd}: new {new}; law types',{d:sum(1 for k in graph if k[0]==d) for d in range(5,D+1)},f'exact checks {checks} {time.time()-T0:.0f}s',flush=True)
    if not new:break
print('CLOSED EXACTLY at width',D)
json.dump([[d,list(v),n] for (d,v),n in graph.items()],open(f'exact_laws_{D}.json','w'))
if D==6:
    P=pats(6)[0]
    for (d,v),n in graph.items():
        if d==6:
            m=pats(6)[2];print(n);b={}
            for p,c in zip(P,v): b.setdefault(c*6//int(m[P.index(p)]),[]).append(''.join('abcd'[q] for q in verts(p)))
            for c in sorted(b): print('   ',c,' '.join(b[c]))
