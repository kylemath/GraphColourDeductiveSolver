// Count-level search. State = vector of numbers of interior completions per ring pattern. Build by adding outer vertices.
// Goal: minimise good fraction g = (#colourings with <=3 colours on a 5-ring)/(all) . mode 1: require every interior vertex degree>=5 and no chord at the end ring.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef pair<u,double> E; mt19937_64 rng;
struct D{int r;vector<E> s;vector<int> deg;int V;string h;vector<array<int,3>> dummy;};
u can(const int*c,int r){int m[4]={-1,-1,-1,-1},k=0;u o=1;for(int i=0;i<r;i++){if(m[c[i]]<0)m[c[i]]=k++;o=o<<2|m[c[i]];}return o;}
bool step(const D&d,int pos,int k,int mind,D&o){int r=d.r;for(int j=1;j<k-1;j++)if(d.deg[(pos+j)%r]+1<mind)return false;o.r=r-k+3;o.V=d.V+1;o.deg.clear();o.deg.push_back(d.deg[pos]+1);o.deg.push_back(k);for(int j=k-1;j<r;j++)o.deg.push_back(d.deg[(pos+j)%r]);if(k<=r)o.deg[2]++; if(k==r&&0)return false;
 vector<E>&v=o.s;v.clear();int c[32],n[32];for(auto&[x0,w]:d.s){u x=x0;for(int i=r-1;i>=0;i--){c[i]=x&3;x>>=2;}int f=0;for(int j=0;j<k;j++)f|=1<<c[(pos+j)%r];bool u3=false;int used=0;for(int i=0;i<r;i++)used|=1<<c[i];for(int y=0;y<4;y++)if(!(f>>y&1)){int q=0;n[q++]=c[pos];n[q++]=y;for(int j=k-1;j<r;j++)n[q++]=c[(pos+j)%r];v.push_back({can(n,q),w});}
 // patterns using only 2 colours: y=2,3 are equivalent, both map to the same pattern and each stands for half as many labelled colourings; handle by weights below
 }
 sort(v.begin(),v.end(),[](const E&a,const E&b){return a.first<b.first;});size_t m=0;for(size_t i=0;i<v.size();i++){if(m&&v[m-1].first==v[i].first)v[m-1].second+=v[i].second;else v[m++]=v[i];}v.resize(m);double t=0;for(auto&e:v)t+=e.second;if(t<=0){puts("ZERO");exit(1);}for(auto&e:v)e.second/=t;o.h=d.h+" "+to_string(pos)+","+to_string(k);return true;}
int main(int a,char**v){rng.seed(atoi(v[1]));int R=atoi(v[2]);double lim=atof(v[3]);int mind=atoi(v[4]);int beam=atoi(v[5]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 // labelled weights: store s as labelled count/ (4*3*2) for >=3 colours, /12 for 2 colours => 2-colour pattern p (weight w labelled=12 w): y gives 2 labelled->24-type : contributes w*12*2/24 = w total, i.e. each y contributes w/2
 double best=1;D bd;long tot=0;map<int,double> bV;
 auto good=[&](const D&d){double g=0;for(auto&[x,w]:d.s){int m=0;u y=x;for(int i=0;i<5;i++){m|=1<<(y&3);y>>=2;}if(m!=15)g+=w;}return g;};
 while(el()<lim){ // population per ring size, evolve by potential: for r=5 good fraction; for others random/greedy lookahead
  D s;s.r=3;s.V=3;int c0[3]={0,1,2};s.s={{can(c0,3),1.0}};s.deg={2,2,2};vector<D> pop={s};int L=15+rng()%60;
  for(int t=0;t<L&&el()<lim;t++){vector<pair<double,D>> nx;for(auto&d:pop)for(int q=0;q<4;q++){int k;do{double z=(rng()%1000)/1000.;k=z<.36?2:z<.66?3:z<.86?4:z<.95?5:6;}while(k>d.r||d.r-k+3>R||d.r-k+3<4);D o;if(!step(d,rng()%d.r,k,mind,o))continue;tot++;
     // score: average over rotations of best closing to ring 5 is costly; use estimate: weight on patterns with 4 colours in windows of 5
     double sc; if(o.r==5){double g=good(o);sc=g; if(!bV.count(o.V)||g<bV[o.V])bV[o.V]=g; if(g<best){best=g;bd=o;printf("g=%.6f V=%d t=%.0f\n",g,o.V,el());fflush(stdout);}}
     else {sc=0;double mnw=1;for(int p=0;p<o.r;p++){double w=0;for(auto&[x,ww]:o.s){int m=0;for(int j=0;j<min(5,o.r);j++)m|=1<<(x>>(2*((p+j)%o.r))&3);if(m!=15)w+=ww;}mnw=min(mnw,w);}sc=mnw;}
     sc+=0.05*(rng()%1000)/1000.; nx.push_back({sc,move(o)});}
   if(nx.empty())break;int B=min<int>(beam,nx.size());partial_sort(nx.begin(),nx.begin()+B,nx.end(),[](auto&a,auto&b){return a.first<b.first;});pop.clear();for(int i=0;i<B;i++)pop.push_back(move(nx[i].second));}}
 printf("R=%d mind=%d states=%ld best g=%.6f V=%d\n",R,mind,tot,best,bd.V);for(auto&[x,w]:bd.s){string q;u y=x;for(int i=0;i<5;i++){q+=char('a'+(y&3));y>>=2;}reverse(q.begin(),q.end());printf("  %s %.5f\n",q.c_str(),w);}printf("h:%s\n",bd.h.c_str());for(auto&[V,g]:bV)if(V%6==0)printf(" V%d:%.4f",V,g);puts("");}
