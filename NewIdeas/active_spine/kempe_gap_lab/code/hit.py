import numpy as np, scipy.sparse as sp, sys, time
from scipy.optimize import milp, LinearConstraint, Bounds, linprog
def load():
    L={};r=None
    for l in open('lists.txt'):
        t=l.split()
        if t[0]=='R': r=int(t[1]);L[r]=([],[])
        elif t[0]=='P': L[r][0].append(t[1])
        else: L[r][1].append((int(t[1]),[int(x) for x in t[2:]]))
    return L
if __name__=='__main__':
    L=load()
    for r in range(4,9):
        P,S=L[r];n=len(P);rows=[i for i,(k,s) in enumerate(S) for _ in s];cs=[x for k,s in S for x in s]
        A=sp.csr_matrix((np.ones(len(cs)),(rows,cs)),shape=(len(S),n))
        t=time.time();lp=linprog(np.ones(n),A_ub=-A,b_ub=-np.ones(len(S)),bounds=(0,None),method='highs')
        res=milp(np.ones(n),constraints=LinearConstraint(A,1,np.inf),integrality=np.ones(n),bounds=Bounds(0,1),options={'time_limit':120})
        print(f'r={r} patterns {n} constraints {len(S)} LP {lp.fun:.4f} ILP {res.fun} (bound {res.mip_dual_bound}) target {2**(r-3)} {time.time()-t:.0f}s',flush=True)
        if r<=5: print('   example', [P[i] for i in range(n) if res.x[i]>.5])
