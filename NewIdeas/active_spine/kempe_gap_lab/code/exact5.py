# Exact integer checks. Labelled counts of 4-colourings of ring that extend, by explicit transfer; independent of frac.cpp.
import random,itertools,sys
from fractions import Fraction as F
from collections import defaultdict
def start(): return {p:1 for p in itertools.permutations(range(4),3)},[2,2,2]
def step(st,deg,pos,k):
    r=len(deg);o=defaultdict(int)
    for s,w in st.items():
        s=s[pos:]+s[:pos]; used=set(s[:k])
        for y in range(4):
            if y not in used:o[(s[0],y)+s[k-1:]]+=w
    d=deg[pos:]+deg[:pos]; nd=[d[0]+1,k]+d[k-1:]
    if len(nd)>=3: nd[2]+=1
    return dict(o),nd,[x+1 for x in d[1:k-1]]
def good(st): 
    t=sum(st.values()); g=sum(w for s,w in st.items() if len(set(s))<=3); return F(g,t)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); mn={}; cnt=0; mn5={}
    import time;t0=time.time()
    while time.time()-t0<float(sys.argv[2]):
        st,deg=start(); interior=[]
        for _ in range(rng.randint(3,45)):
            r=len(deg);k=rng.choice([2,2,2,3,3,3,4,4,5,6])
            if k>r or not 3<=r-k+3<=7: continue
            st,deg,i=step(st,deg,rng.randrange(r),k); interior+=i; r=len(deg)
            g=good(st);cnt+=1
            if r not in mn or g<mn[r]: mn[r]=g
            if min(interior+[9])>=5 and min(deg)>=4 and (r not in mn5 or g<mn5[r]): mn5[r]=g
    print('regions',cnt,'exact min good fraction by degree of the removed vertex:',{r:str(mn[r]) for r in sorted(mn)}); print(' with interior degrees>=5 and boundary degrees>=4 inside:',{r:(str(mn5[r]),round(float(mn5[r]),4)) for r in sorted(mn5)})
