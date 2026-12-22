import sys;sys.path.insert(0,'/home/claude/p1')
import networkx as nx,hole2
A='/home/claude/righi/kempe-degree-five/'
for n,p in (('g67','anc/witness67.txt'),('g81','anc/witness81.txt'),('g87','anc/witness87.txt'),('g99','notes/lock87/witness99.txt'),('g137','notes/quick_dec15/r4_witness_i6c_137.txt')):
    V,E,c=hole2.read(A+p);G=nx.Graph(E);ok,emb=nx.check_planarity(G)
    open(n,'w').write(f'V {V}\n');f=open(n+'.rot','w');f.write(' '.join(str(c.get(i,-1)) for i in range(V))+'\n')
    for i in range(V): f.write(' '.join(map(str,emb.neighbors_cw_order(i)))+'\n')
