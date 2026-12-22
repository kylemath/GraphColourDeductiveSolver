# Moving-hole game: state=(h, proper 4-col of T-h). Moves: Kempe swap in T-h; slide hole to nbr r whose colour is unique on N(h).
# WIN: some colour missing on N(h).  0-1 BFS by number of slides, starting from the whole trapped class.
import sys,itertools,io,contextlib,collections,time
import check
A='/home/claude/righi/kempe-degree-five/anc/'
def closure(adj,V,h,c0,cap):
    D=[v for v in range(V) if v!=h]; 
    st=[c0]; cls={check.canon(c0,D):c0}
    while st:
        c=st.pop()
        if len({c[y] for y in adj[h]})<4: return 'WIN',cls
        for a,b in itertools.combinations(range(4),2):
            left={v for v in D if c[v] in(a,b)}
            while left:
                x=left.pop();comp={x};q=[x]
                while q:
                    y=q.pop()
                    for z in adj[y]&left: left.discard(z);comp.add(z);q.append(z)
                d=dict(c)
                for y in comp:d[y]=a+b-c[y]
                u=check.canon(d,D)
                if u not in cls: cls[u]=d;st.append(d)
        if len(cls)>cap: return 'CAP',cls
    return 'TRAP',cls
if __name__=="__main__":
  for w in ('witness87','witness81','witness67'):
      with contextlib.redirect_stdout(io.StringIO()): V,G,cls,D,faces=check.run(A+w+'.txt')
      adj={v:set(G[v]) for v in G}
      start=dict(zip(D,next(iter(cls)))); res,C=closure(adj,V,0,start,10**5); print(w,'hole at 0:',res,len(C))
      out=collections.Counter(); ex={}
      for u,c in C.items():
          cnt=collections.Counter(c[y] for y in adj[0])
          for r in adj[0]:
              if cnt[c[r]]==1:
                  d={v:x for v,x in c.items() if v!=r}; d[0]=c[r]
                  assert all(d[a]!=d[b] for a,b in G.edges() if a!=r and b!=r)
                  R,CC=closure(adj,V,r,d,20000); out[(r,len(adj[r]),R)]+=1; ex.setdefault(R,[]).append(len(CC))
      print('  after ONE slide:',dict(out)); print('  states explored before result:',{k:(min(v),max(v)) for k,v in ex.items()})
  