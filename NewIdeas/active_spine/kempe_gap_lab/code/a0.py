import sys,time
sys.path[:0]=['/home/claude/repo/g/NewIdeas/archive/ueno_jordan_tether','/home/claude/p1']
import ueno_core as uc, check, io, contextlib
A='/home/claude/righi/kempe-degree-five/anc/'
for w in ('witness87','witness81','witness67'):
    with contextlib.redirect_stdout(io.StringIO()): V,G,cls,D,faces=check.run(A+w+'.txt')
    T=uc.triang_from_faces(V,[tuple(f) for f in faces],w); cyc=uc.get_vertex_cycle(T,0)
    print(w,'repo tests: kappa5',uc.is_kappa5(T),'nontrivial 5-cuts',len(uc.find_nontrivial_5cuts(T)))
    t0=next(iter(cls)); raw=[-1]*V
    for v,x in zip(D,t0): raw[v]=x
   
    raw0=list(raw); L=0; safe=0; seen=[]
    while True:
        r=uc.ialpha_involution(T,0,cyc,raw)
        if L==0: print('  keys',list(r.keys()))
        seen.append(r); 
        raw=uc.ueno_step_plus_raw(T,0,cyc,raw); L+=1
        assert raw is not None
        if raw==raw0 or L>200: break
    print('  R+ period',L); 
    for k in seen[0]:
        v=[s[k] for s in seen]
        if all(isinstance(x,(bool,int)) for x in v): print('   ',k,v)
