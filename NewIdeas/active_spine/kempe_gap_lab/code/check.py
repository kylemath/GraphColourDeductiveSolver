import sys, itertools, collections
import networkx as nx
def load(p):
    E=[];V=0;cols=[]
    for l in open(p):
        if l.startswith('#') or not l.strip(): continue
        t=l.split()
        if t[0]=='V': V=int(t[1])
        elif t[0]=='E': E.append((int(t[1]),int(t[2])))
        elif t[0]=='C': cols.append(t[-1])
        else: cols.append(t[-1]); print('  other record:',t[0])
    return V,E,cols
def canon(c,vs):
    m={};return tuple(m.setdefault(c[v],len(m)) for v in vs)
def run(p):
    V,E,cols=load(p); G=nx.Graph(E); print('==',p.split('/')[-1],'V',V,'E',len(set(map(frozenset,E))),'colourings listed',len(cols))
    ok,emb=nx.check_planarity(G); assert ok and G.number_of_nodes()==V and G.number_of_edges()==3*V-6
    faces=set(); 
    seen=set()
    for a,b in emb.edges():
        if (a,b) in seen: continue
        faces.add(frozenset(emb.traverse_face(a,b,seen)))
    assert all(len(f)==3 for f in faces) and len(faces)==2*V-4
    adj={v:set(G[v]) for v in G}
    print('  planar triangulation OK; degrees',dict(sorted(collections.Counter(len(adj[v]) for v in G).items())),'deg v0',len(adj[0]))
    # separating cycles of length 3,4,5
    bad=collections.Counter()
    def sep(S):
        H=set(G)-set(S); cs=[]
        while H:
            st=[H.pop()];n=1
            while st:
                x=st.pop()
                for y in adj[x]&H: H.discard(y);st.append(y);n+=1
            cs.append(n)
        return cs
    done=set()
    def ext(path,k):
        a=path[0];x=path[-1]
        if len(path)==k:
            if a in adj[x]:
                fs=frozenset(path)
                if (k,fs) in done: return
                done.add((k,fs)); cs=sep(path)
                if len(cs)>1 and (k<5 or min(cs)>1): bad[k]+=1
            return
        for y in adj[x]:
            if y>a and y not in path: ext(path+[y],k)
    for k in (3,4,5):
        for a in G: ext([a],k)
    print('  separating 3-,4-cycles and nontrivial 5-cycles:',dict(bad),'=> internally 6-connected:',not bad)
    D=[v for v in G if v!=0]; ring=sorted(adj[0])
    c0={v:cols[0][v-1] for v in D}
    # recolour letters to ints
    m={ch:i for i,ch in enumerate(sorted(set(c0.values())))}; c0={v:m[x] for v,x in c0.items()}; assert len(m)==4
    st=[canon(c0,D)]; cls={st[0]}; edges=set()
    while st:
        t=st.pop(); c=dict(zip(D,t))
        assert all(c[a]!=c[b] for a,b in G.edges() if a and b)
        for a,b in itertools.combinations(range(4),2):
            left={v for v in D if c[v] in(a,b)}
            while left:
                x=left.pop();comp={x};q=[x]
                while q:
                    y=q.pop()
                    for z in adj[y]&left: left.discard(z);comp.add(z);q.append(z)
                d=dict(c)
                for y in comp:d[y]=a+b-c[y]
                u=canon(d,D)
                if u!=t: edges.add(frozenset((t,u)))
                if u not in cls: cls.add(u);st.append(u)
        assert len(cls)<200000
    ringcols=collections.Counter(len({dict(zip(D,t))[v] for v in ring}) for t in cls)
    print('  FULL Kempe class size (up to colour names):',len(cls),'; colours used on N(v0):',dict(ringcols),'; class graph edges',len(edges))
    print('  => v0 is TRAPPED' if set(ringcols)=={4} else '  => v0 can be freed')
    # whole graph 4-colourable?
    f=[l.split()[-1] for l in open(p.replace('.txt','_full4col.txt')) if l.startswith('F')][0]
    print('  listed 4-colouring of whole graph proper:',all(f[a]!=f[b] for a,b in G.edges()) and len(set(f))==4)
    return V,G,cls,D,faces
if __name__=='__main__':
    for w in sys.argv[1:]: run(w)
