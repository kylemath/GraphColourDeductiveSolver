# Induction-step test. S = abstract Kempe-consistent set on r legs.
# E_i(S) = patterns on r-1 legs from i,i+1 different (fused to third colour); Q_i(S) = on r-2 legs from i,i+1 equal.
# Hyp A(i): |E_i|>=2^(r-4).  Hyp B(i): |Q_i|>=2^(r-5) .  Is |S|<=2^(r-3)-1 possible?
import sys,time
from kempe_min import *
def proj(p,i):
    r=len(p);q=p[i:]+p[:i]
    a,b=q[0],q[1]
    return ('Q',canon(q[2:])) if a==b else ('E',canon((6-a-b,)+q[2:]))   # 1+2+3=6 -> third colour
def solve(r,A,B,k,verbose=False,cap=None):
    P,ix,cl,pool=build(r); cl=list(cl); top=[pool.top]
    def new(): top[0]+=1; return top[0]
    def need(i,kind,m):
        d={}
        for p in P:
            t=proj(p,i)
            if t[0]==kind: d.setdefault(t[1],[]).append(ix[p])
        zs=[]
        for t,l in d.items():
            z=new(); zs.append(z); cl.append([-z]+l)
        c=CardEnc.atleast(lits=zs,bound=m,top_id=top[0],encoding=EncType.seqcounter if len(zs)<100 else EncType.totalizer); top[0]=max(top[0],c.nv); cl.extend(c.clauses)
    for i in A: need(i,'E',2**(r-4))
    for i in B: need(i,'Q',max(1,2**(r-5) if r>=5 else 1))
    c=CardEnc.atmost(lits=list(range(1,len(P)+1)),bound=k,top_id=top[0],encoding=EncType.seqcounter if r<8 else EncType.totalizer)
    with Cadical153(bootstrap_with=cl+c.clauses) as s:
        if s.solve():
            m=s.get_model(); S=[q for q in P if m[ix[q]-1]>0]
            # verify directly
            for i in A: assert len({proj(p,i) for p in S if proj(p,i)[0]=='E'})>=2**(r-4)
            for i in B: assert len({proj(p,i) for p in S if proj(p,i)[0]=='Q'})>=max(1,2**(r-5) if r>=5 else 1)
            return S
if __name__=='__main__':
    for r in range(4,8):
        k=2**(r-3)-1
        for name,A,B in (('A(0) only',[0],[]),('A(0)+B(0)',[0],[0]),('A(all)',range(r),[]),('A(all)+B(all)',range(r),range(r))):
            t=time.time();s=solve(r,A,B,k); print(r,name,'-> size <',k+1,':','IMPOSSIBLE (step holds)' if s is None else ('counterexample size',len(s),s if len(s)<8 else ''),f'{time.time()-t:.1f}s',flush=True)
