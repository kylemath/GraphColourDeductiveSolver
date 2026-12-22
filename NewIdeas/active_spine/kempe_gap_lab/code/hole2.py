import sys,itertools,collections,time,networkx as nx,check
from hole import closure
def test(name,V,E,c0,cap=60000):
    G=nx.Graph(E); ok,_=nx.check_planarity(G); assert ok and G.number_of_edges()==3*V-6 and G.number_of_nodes()==V
    adj={v:set(G[v]) for v in G}; D=[v for v in range(V) if v]
    res,C=closure(adj,V,0,c0,10**5); out=collections.Counter(); proper=True; mx=0
    if res!='TRAP': print(name,'not a trap:',res); return
    for c in C.values():
        cnt=collections.Counter(c[y] for y in adj[0])
        for r in adj[0]:
            if cnt[c[r]]==1:
                d={v:x for v,x in c.items() if v!=r}; d[0]=c[r]
                Rr,CC=closure(adj,V,r,d,cap); out[Rr]+=1; mx=max(mx,len(CC))
                if Rr=='WIN':
                    # independently confirm a proper 4-colouring of the whole graph results
                    f=None
                    for e in CC.values():
                        m=set(range(4))-{e[y] for y in adj[r]}
                        if m: f=dict(e); f[r]=m.pop(); break
                    proper&= f is not None and len(f)==V and all(f[a]!=f[b] for a,b in G.edges())
    print(f'{name}: V={V} min degree {min(len(adj[v]) for v in adj)} trap size {len(C)}; slides {sum(out.values())}: {dict(out)}; final colourings proper: {proper}; max explored {mx}',flush=True)
def read(p):
    V,E,cols=check.load(p); m={ch:i for i,ch in enumerate('abcd')}; s=cols[0]
    if not set(s)<=set(m): m={ch:i for i,ch in enumerate(sorted(set(s)))}
    return V,E,{i+1:m[x] for i,x in enumerate(s)}
if __name__=='__main__':
    R=sys.argv[1]
    for n,p in (('G67','anc/witness67.txt'),('G81','anc/witness81.txt'),('G87','anc/witness87.txt'),('N99','notes/lock87/witness99.txt'),('N137','notes/quick_dec15/r4_witness_i6c_137.txt'),('N142','notes/quick_dec15/r4_witness_i6c_notwin_142.txt')):
        t=time.time()
        try: test(n,*read(R+'/'+p))
        except Exception as e: print(n,'ERR',repr(e))
