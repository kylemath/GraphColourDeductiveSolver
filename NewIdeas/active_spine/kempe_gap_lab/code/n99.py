import collections,random,itertools,hole2,check,networkx as nx
from hole import closure
R='/home/claude/righi/kempe-degree-five/'
V,E,c0=hole2.read(R+'notes/lock87/witness99.txt'); G=nx.Graph(E); adj={v:set(G[v]) for v in G}
_,C=closure(adj,V,0,c0,10**5); print('degrees of ring',[len(adj[r]) for r in sorted(adj[0])])
rng=random.Random(1); n=0; steps=[]
for c in C.values():
    cnt=collections.Counter(c[y] for y in adj[0])
    for r in adj[0]:
        if cnt[c[r]]!=1: continue
        n+=1; d={v:x for v,x in c.items() if v!=r}; d[0]=c[r]; best=None
        for tr in range(40):   # random Kempe walks: finds a win without exhausting the class
            e=dict(d)
            for s in range(3000):
                if len({e[y] for y in adj[r]})<4: best=s if best is None else min(best,s); break
                v=rng.choice(list(e)); a=e[v]; b=rng.choice([x for x in range(4) if x!=a]); q=[v];K={v}
                while q:
                    x=q.pop()
                    for z in adj[x]:
                        if z not in K and z!=r and e[z] in(a,b): K.add(z);q.append(z)
                for x in K:e[x]=a+b-e[x]
        steps.append(best)
print('slides',n,'won',sum(s is not None for s in steps),'fewest swaps seen, max over slides',max(s for s in steps if s is not None))
