// Exhaustive check: every coprime a+b=c with c<=N has 2c <= rad(abc)^2.
// A violation needs ra*rb*rc < sqrt(2c); order so ra<=rb, then ra^2*rc < sqrt(2N).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t gcd(uint64_t x,uint64_t y){while(y){uint64_t t=x%y;x=y;y=t;}return x;}
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10);
  uint32_t*rad=malloc((N+1)*sizeof(uint32_t)); if(!rad){puts("nomem");return 1;}
  for(uint64_t i=0;i<=N;i++)rad[i]=1;
  for(uint64_t p=2;p<=N;p++) if(rad[p]==1) for(uint64_t m=p;m<=N;m+=p) rad[m]*=(uint32_t)p;
  double B=sqrt(2.0*N);
  // small-radical a's: rad[a] < sqrt(B)
  uint64_t sb=(uint64_t)sqrt(B)+1; uint64_t na=0,cap=1<<20; uint32_t*A=malloc(cap*4);
  for(uint64_t a=1;a<=N;a++) if(rad[a]<sb){ if(na==cap){cap*=2;A=realloc(A,cap*4);} A[na++]=(uint32_t)a; }
  uint64_t viol=0,eq=0,pairs=0,cands=0;
  for(uint64_t c=2;c<=N;c++){
    uint64_t rc=rad[c]; if((double)rc*rc>=2.0*c) continue; cands++;
    double lim=sqrt(2.0*c)/rc; // need ra^2 < lim (ra<=rb), and ra*rb<lim
    for(uint64_t i=0;i<na;i++){ uint64_t a=A[i]; if(a>=c) break; uint64_t ra=rad[a];
      if((double)ra*ra>=lim) continue; pairs++;
      uint64_t b=c-a; unsigned __int128 r=(unsigned __int128)ra*rad[b]*rc;
      if(r*r<= (unsigned __int128)2*c){ if(gcd(a,c)!=1) continue;
        if(r*r==(unsigned __int128)2*c){eq++; printf("equality %llu + %llu = %llu rad=%llu\n",(unsigned long long)a,(unsigned long long)b,(unsigned long long)c,(unsigned long long)r);}
        else {viol++; printf("VIOLATION %llu + %llu = %llu rad=%llu\n",(unsigned long long)a,(unsigned long long)b,(unsigned long long)c,(unsigned long long)r);} } } }
  printf("N=%llu small-radical a: %llu, c candidates: %llu, pairs tested: %llu, equalities: %llu, violations: %llu\n",(unsigned long long)N,(unsigned long long)na,(unsigned long long)cands,(unsigned long long)pairs,(unsigned long long)eq,(unsigned long long)viol);
  return 0;}
