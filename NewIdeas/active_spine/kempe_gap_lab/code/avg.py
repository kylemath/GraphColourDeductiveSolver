# minimise  r*N - 2*sum_i |E_i|  over abstract Kempe-consistent S  (weights: sequences=6/3, or patterns=1)
import sys,time,numpy as np,scipy.sparse as sp
from scipy.optimize import milp,LinearConstraint,Bounds
from kempe_min import *
from step import proj
def run(r,mode,obj='avg',tl=200):
    P,ix,cl,pool=build(r); nv=pool.top; w=lambda p:1 if mode=='pat' else (3 if len(set(p))==1 else 6)
    rows=[];lo=[]
    for c in cl:
        rows.append({abs(l)-1:(1 if l>0 else -1) for l in c}); lo.append(1-sum(l<0 for l in c))
    c=[0.0]*nv
    for p in P:c[ix[p]-1]=r*w(p)
    n=nv
    for i in range(r):
        d={}
        for p in P:
            t=proj(p,i)
            if t[0]=='E': d.setdefault(t[1],set()).add(ix[p]-1)
        for t,l in d.items():
            c.append(-2.0*w(t)); rows.append({**{j:1 for j in l},n:-1}); lo.append(0); n+=1
    rows.append({ix[p]-1:1 for p in P}); lo.append(1)
    A=sp.lil_matrix((len(rows),n))
    for a,d in enumerate(rows):
        for j,v in d.items():A[a,j]=v
    res=milp(np.array(c),constraints=LinearConstraint(A.tocsr(),np.array(lo),np.inf),integrality=np.ones(n),bounds=Bounds(0,1),options={'time_limit':tl})
    S=[p for p in P if res.x is not None and res.x[ix[p]-1]>.5]
    print(f'r={r} {mode}: min of r*N-2*sum|E_i| = {res.fun} bound {res.mip_dual_bound}  size {len(S)} {S if len(S)<7 else ""}',flush=True)
for r in range(3,8):
    for mode in('seq','pat'): run(r,mode)
