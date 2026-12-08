// Sieve-free exhaustive search for coprime a+b=c, c<=X, with rad(abc)^2 < Q*c  (Q=2: violation of 2c<=rad^2).
// If r1<=r2<=r3 are the three radicals then r1*r2*r3 < sqrt(Q c) and c <= 2*max(u,m) for the two numbers u,m
// carrying r1,r2, so (r1*r2^2)^2 < 2*Q*max(u,m).  Enumerate such pairs; third number is u+m or |u-m|.
// usage: big X Q shard nshards
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 X,Q; static uint32_t pr[6000]; static int np;
typedef struct{uint32_t r; u64 v;} E; static E*el; static u64 ne,cap; static u64 Rmax;
static void push(u64 v,u64 r){ if(ne==cap){cap=cap?cap*2:1<<20; el=realloc(el,cap*sizeof(E)); if(!el){puts("nomem");exit(1);} } el[ne].r=(uint32_t)r; el[ne].v=v; ne++; }
static void dfs(u64 n,u64 r,int i){ push(n,r);
  for(int j=i;j<np;j++){ u64 p=pr[j]; if(r*p>=Rmax) break; if(n>X/p) break;
    u64 t=n; while(t<=X/p){ t*=p; dfs(t,r*p,j+1);} } }
static int cmp(const void*a,const void*b){const E*x=a,*y=b; if(x->r!=y->r) return x->r<y->r?-1:1; return x->v<y->v?-1:(x->v>y->v);}
static u64 isqrt(u128 n){ u64 s=(u64)sqrtl((long double)n); while((u128)s*s>n)s--; while((u128)(s+1)*(s+1)<=n)s++; return s;}
static u64 gcd(u64 x,u64 y){while(y){u64 t=x%y;x=y;y=t;}return x;}
// rad(z) if rad(z)<=L else 0
static u64 radlim(u64 z,u64 L){ u64 rp=1,m=z; u64 T=isqrt(L);
  for(int j=0;j<np&&pr[j]<=T;j++){ u64 p=pr[j]; if(m%p==0){ do m/=p; while(m%p==0); rp*=p; if(rp>L) return 0; if(m==1) return rp; } }
  if(m==1) return rp; u64 lim=L/rp; if(lim<=T) return 0;
  if(m<=lim) return rp*m;
  // largest exponent first, so the base found is the prime itself (m = q^4 must give q, not q^2)
  for(int k=63;k>=2;k--){ u64 q=(u64)(powl((long double)m,1.0L/k)+0.5L); if(q<=T) continue;
    for(u64 c=(q>1?q-1:1);c<=q+1;c++){ if(c<=T) continue; u128 t=1; for(int i=0;i<k;i++){t*=c; if(t>m)break;} if(t==m){ if(c<=lim) return rp*c; else return 0; } } }
  return 0; }
static u64 found=0,eq=0,tests=0;
static void test(u64 a,u64 b,u64 c,u64 r12){ // r12 = rad(a)rad(b) for the two enumerated numbers among a,b,c ; z is the third
  (void)a;(void)b;(void)c;(void)r12; }
static void trip(u64 u,u64 m,u64 r1,u64 r2,u64 z,u64 c){ tests++; u64 s=isqrt((u128)Q*c); u64 L=s/(r1*r2); if(!L) return;
  u64 rz=radlim(z,L); if(!rz) return; u128 R=(u128)r1*r2*rz; if(R*R<(u128)Q*c){ found++; u64 x=u,y=m,w=z; // print sorted
    u64 t; if(x>y){t=x;x=y;y=t;} if(y>w){t=y;y=w;w=t;} if(x>y){t=x;x=y;y=t;}
    printf("HIT %llu + %llu = %llu rad=%llu\n",(unsigned long long)x,(unsigned long long)y,(unsigned long long)w,(unsigned long long)(u64)R);} }
int main(int argc,char**argv){ X=strtoull(argv[1],0,10); Q=strtoull(argv[2],0,10); u64 sh=argc>3?strtoull(argv[3],0,10):0, ns=argc>4?strtoull(argv[4],0,10):1;
  static char sv[50001]; for(int i=2;i<=50000;i++) if(!sv[i]){ pr[np++]=i; for(int j=2*i;j<=50000;j+=i) sv[j]=1; }
  Rmax=isqrt(isqrt((u128)2*Q*X))+2; if(Rmax>49000){puts("X too large for prime table");return 1;}
  dfs(1,1,0); qsort(el,ne,sizeof(E),cmp);
  // groups
  u64 ng=0; u64*gs=malloc((ne+1)*8); for(u64 i=0;i<ne;i++) if(i==0||el[i].r!=el[i-1].r) gs[ng++]=i; gs[ng]=ne;
  fprintf(stderr,"X=%llu Q=%llu Rmax=%llu elements=%llu groups=%llu\n",(unsigned long long)X,(unsigned long long)Q,(unsigned long long)Rmax,(unsigned long long)ne,(unsigned long long)ng);
  u128 lim2=(u128)2*Q*X; u64 pairs=0;
  for(u64 g2=0;g2<ng;g2++){ if(g2%ns!=sh) continue; u64 r2=el[gs[g2]].r;
    for(u64 g1=0;g1<=g2;g1++){ u64 r1=el[gs[g1]].r; u128 w=(u128)r1*r2*r2; if(w*w>=lim2) break; if(g1==g2&&r1!=1) continue; if(gcd(r1,r2)!=1) continue;
      u128 W=w*w; // need 2Q*max(u,m) > W
      for(u64 j=gs[g2];j<gs[g2+1];j++){ u64 m=el[j].v; u64 i0=gs[g1];
        if(!((u128)2*Q*m>W)){ u64 lo=gs[g1],hi=gs[g1+1]; while(lo<hi){u64 md=(lo+hi)/2; if((u128)2*Q*el[md].v>W) hi=md; else lo=md+1;} i0=lo; }
        for(u64 i=i0;i<gs[g1+1];i++){ u64 u=el[i].v; if(g1==g2&&i>j) break; pairs++;
          if(u<=X-m||m<=X-u){ if(u+m<=X) trip(u,m,r1,r2,u+m,u+m); }
          if(u!=m){ u64 mx=u>m?u:m, d=u>m?u-m:m-u; trip(u,m,r1,r2,d,mx); } } } } }
  printf("X=%llu Q=%llu shard %llu/%llu: elements=%llu pairs=%llu hits=%llu\n",(unsigned long long)X,(unsigned long long)Q,(unsigned long long)sh,(unsigned long long)ns,(unsigned long long)ne,(unsigned long long)pairs,(unsigned long long)found);
  return 0; }
