import sys,time
from kempe_min import *
from hit import load
L=load()
XOR={}
def edgeword(s):  # vertex pattern 'abacd' -> colours 0..3 as K4 elements -> xor of neighbours
    v=[ord(c)-97 for c in s];return canon(tuple(v[i]^v[(i+1)%len(v)] for i in range(len(v))))
if __name__=='__main__':
    for r in range(4,9):
        t=time.time();P,ix,cl,pool=build(r);VP,S=L[r]; mp=[ix[edgeword(s)] for s in VP]; assert len(set(mp))==len(P)
        hit=[[mp[j] for j in s] for k,s in S]
        # sanity: each worst-case set is Kempe consistent and hits all others
        sets=[set(h) for h in hit]; 
        if r<=7: assert all(a&b for a in sets[:200] for b in sets)
        bad=0
        for h in sets[:300]:
            with Cadical153(bootstrap_with=cl) as s0:
                if not s0.solve(assumptions=[x if x in h else -x for x in range(1,len(P)+1)]): bad+=1
        tgt=2**(r-3)
        def find(k,extra=[]):
            c=CardEnc.atmost(lits=list(range(1,len(P)+1)),bound=k,top_id=pool.top,encoding=EncType.seqcounter if r<8 else EncType.totalizer)
            with Cadical153(bootstrap_with=cl+hit+extra+c.clauses) as s:
                if s.solve():
                    m=s.get_model(); return [q for q in P if m[ix[q]-1]>0]
        a=find(tgt);b=find(tgt-1)
        print(f'r={r}: worst-case sets non-consistent: {bad}; Kempe+hitting: size<= {tgt}: {bool(a)}, size<= {tgt-1}: {None if b is None else (len(b),b[:8])} {time.time()-t:.1f}s',flush=True)
