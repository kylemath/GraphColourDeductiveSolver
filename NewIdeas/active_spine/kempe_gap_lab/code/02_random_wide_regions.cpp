// Adversarial test with wide rings. Disk state = set S of ring colourings up to names. Tests (i) |S|>=2^(r-3); (ii) S empty never.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; mt19937_64 rng;
u can(const int*c,int r){int m[4]={-1,-1,-1,-1},k=0;u o=1;for(int i=0;i<r;i++){if(m[c[i]]<0)m[c[i]]=k++;o=o<<2|m[c[i]];}return o;}
typedef vector<u> S;
S step(const S&s,int r,int pos,int k){S o;o.reserve(s.size()*2);int c[32],n[32];for(u x:s){for(int i=r-1;i>=0;i--){c[i]=x&3;x>>=2;}int f=0;for(int j=0;j<k;j++)f|=1<<c[(pos+j)%r];for(int y=0;y<4;y++)if(!(f>>y&1)){int q=0;n[q++]=c[pos];n[q++]=y;for(int j=k-1;j<r;j++)n[q++]=c[(pos+j)%r];o.push_back(can(n,q));}}sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());return o;}
int main(int a,char**v){rng.seed(atoi(v[1]));int R=atoi(v[2]);double lim=atof(v[3]);int minint=atoi(v[4]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<double> mn(R+1,1e18);vector<long> cnt(R+1,0),eq(R+1,0);long steps=0,walks=0,viol=0;int maxv=0;
 while(el()<lim){walks++;int c0[3]={0,1,2};S s={can(c0,3)};int r=3,V=3;double greed=(rng()%5)/4.0;int len=20+rng()%150;for(int t=0;t<len&&el()<lim;t++){
   vector<tuple<double,int,int>> o;int tries=greed>0?6:1;S bs;int br=0;double bestv=1e18;for(int q=0;q<tries;q++){int k; do{double z=(rng()%1000)/1000.;k=z<.38?2:z<.68?3:z<.86?4:z<.95?5:6;}while(k>r||r-k+3>R);int pos=rng()%r;S n=step(s,r,pos,k);int nr=r-k+3;double val=log2((double)max<size_t>(1,n.size()))-(nr-3)+(1-greed)*(rng()%100)/25.;if(n.empty()){puts("EMPTY");return 1;}if(val<bestv){bestv=val;bs=n;br=nr;}}
   s=bs;r=br;V++;steps++;cnt[r]++;double ra=s.size()/pow(2,r-3);mn[r]=min(mn[r],ra);if(ra<1){viol++;if(viol<4)printf("VIOLATION r=%d size=%zu V=%d\n",r,s.size(),V);}if(ra==1&&V>r)eq[r]++;maxv=max(maxv,V);}}
 printf("R=%d walks=%ld disks=%ld maxV=%d violations=%ld\n",R,walks,steps,maxv,viol);for(int r=3;r<=R;r++)if(cnt[r])printf("  ring %d: %ld disks, min size/2^(r-3)=%.3f, ties with interior vertices %ld\n",r,cnt[r],mn[r],eq[r]);}
