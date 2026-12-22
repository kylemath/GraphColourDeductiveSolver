# Which worst-case exteriors are NEW at boundary length r?  Old = forced through a triangle on 3 consecutive vertices (from r-1),
# or through identifying v_i=v_{i+2} (from r-2).  For each new Z ask: can a Kempe-consistent S meet all old ones yet miss Z?
import sys,time,random
from kempe_min import *
from hit import load
from both import edgeword
from step import proj
L=load(); sets={}
for r in range(3,9):
    VP,S=L[r]; W=[edgeword(s) for s in VP]; d={}
    for k,s in S: d.setdefault(k,[]).append(frozenset(W[j] for j in s))
    sets[r]=d
allsets=lambda r:[s for v in sets[r].values() for s in v]
def old(r):
    P=sorted({canon(w) for w in words(r)}); out=set()
    lo={ 'E':allsets(r-1) if r-1>=3 else [], 'Q':allsets(r-2) if r-2>=3 else ([frozenset({(1,1)})] if r==4 else [])}
    for i in range(r):
        pr=[(p,proj(p,i)) for p in P]
        for kind in 'EQ':
            for Y in lo[kind]: out.add(frozenset(p for p,t in pr if t[0]==kind and t[1] in Y))
    return P,out
if __name__=='__main__':
    for r in range(4,int(sys.argv[1])+1):
        t0=time.time();P,O=old(r);_,ix,cl,pool=build(r)
        O=list(O); reps={k:v[0] for k,v in sets[r].items()}
        s=Cadical153(bootstrap_with=cl+[[ix[p] for p in o] for o in O])
        cand=[]; 
        for k,Z in reps.items():
            if any(o<=Z for o in O): continue
            cand.append(k)
        def missable(Z): return s.solve(assumptions=[-ix[p] for p in Z])
        indep=[k for k in cand if missable(reps[k])]
        # greedy generating set: add new obstructions (all images) smallest first
        gens=[];rest=sorted(indep,key=lambda k:len(reps[k]))
        while rest:
            k=rest.pop(0)
            if missable(reps[k]):
                gens.append(k)
                for Z in sets[r][k]: s.add_clause([ix[p] for p in Z])
        print(f'r={r}: worst-case types {len(reps)}, not old {len(cand)}, not implied by old {len(indep)}, greedy generators needed {len(gens)}  sizes {[len(reps[k]) for k in gens][:40]} {time.time()-t0:.0f}s',flush=True)
