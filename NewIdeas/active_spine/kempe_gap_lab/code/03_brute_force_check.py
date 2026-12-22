# Independent check: build random disks as explicit graphs, brute-force the ring patterns that extend, compare with 2^(r-3)
# and check polygon triangulations (no interior vertices) give exactly 2^(r-3).
import random,collections
def pats(n,adj,ring):
    order=ring+[v for v in range(n) if v not in ring]; col={}; out=set()
    def ext(i):
        if i==len(order): return True
        v=order[i]
        for c in range(4):
            if all(col.get(y)!=c for y in adj[v]):
                col[v]=c
                if ext(i+1): del col[v]; return True
                del col[v]
        return False
    def rec(i,k):
        if i==len(ring):
            if ext(i): out.add(tuple(col[v] for v in ring))
            return
        v=ring[i]
        for c in range(min(4,k+1)):
            if all(col.get(y)!=c for y in adj[v]):
                col[v]=c; rec(i+1,max(k,c+1)); del col[v]
    rec(0,0); return out
random.seed(5); worst=collections.defaultdict(lambda:9e9); N=collections.Counter(); poly=collections.defaultdict(set)
for t in range(6000):
    ring=[0,1,2]; adj={0:{1,2},1:{0,2},2:{0,1}}; n=3
    for s in range(random.randint(1,16)):
        k=random.choice([2,2,2,3,3,4,5]); r=len(ring)
        if k>r or r-k+3>9: continue
        p=random.randrange(r); q=[ring[(p+j)%r] for j in range(r)]
        adj[n]=set(q[:k]); [adj[x].add(n) for x in q[:k]]; ring=[q[0],n]+q[k-1:]; n+=1
    S=pats(n,adj,ring); r=len(ring); N[r]+=1; worst[r]=min(worst[r],len(S)/2**(r-3))
    if n==r: poly[r].add(len(S))
print('disks',dict(N)); print('min ratio',dict(worst)); print('no interior vertices -> sizes',dict(poly))
