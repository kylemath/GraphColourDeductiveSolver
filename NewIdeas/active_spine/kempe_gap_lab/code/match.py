# Checks: mean chance that v_(i-1), v_(i+1) match on a 5-ring = (1 + good share)/5, exactly, on random regions. So share>=1/4 <=> chance>=1/4.
import random
from fractions import Fraction as F
from exact5 import *
rng=random.Random(9);n=0;lo=9
while n<20000:
    st,deg=start()
    for _ in range(rng.randint(2,25)):
        r=len(deg);k=rng.choice([2,2,3,3,4,5])
        if k>r or not 3<=r-k+3<=7: continue
        st,deg,_i=step(st,deg,rng.randrange(r),k)
        if len(deg)==5:
            t=sum(st.values());m=F(sum(w*sum(s[i-1]==s[(i+1)%5] for i in range(5)) for s,w in st.items()),5*t)
            assert m==(1+good(st))/5; assert m>=F(1,4); n+=1; lo=min(lo,m)
print('regions checked exactly:',n,'identity mean match chance=(1+good share)/5 holds; lowest match chance',lo)
