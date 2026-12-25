/* Independent check of the first-moment exponent behind Theorem 2 of P. Kataria's preprint
 * (github.com/Sovi11/erdos-1182: F(n) <= 11n/2 and F(n) <= 5.03 n for large n).  Not used in proof.md.
 *
 * Claim checked: for every a=(a0..a4) with 0<=a_i<=CAP, sum a_i=1, there is x in (0,inf)^5 with
 *   G(a;x) = (d-1) sum a_i ln a_i + (d/2) ln Q(x) - d sum a_i ln x_i + eps ln(1-2 s(a))  <= -DELTA,
 *   Q(x) = (sum x)^2 - 2 sum x_i x_{i+1},  s(a) = sum a_i a_{i+1}   (indices mod 5).
 * Method: branch and bound over boxes [l,u].  For fixed x the function
 *   (d-1) sum a_i ln a_i - d sum a_i ln x_i + const   is convex in a, so on the polytope
 *   {l<=a<=u, sum a=1} it is maximal at a vertex (all coordinates but one at a bound).
 *   The last term is at most eps ln(1-2 s(l)).  ANY x>0 gives a valid bound; x is chosen by a
 *   scaling iteration at the centre and its accuracy is irrelevant for correctness.
 * Symmetry: s, Q are invariant under the dihedral group of the 5-cycle, so a0=max a_i and a1>=a4 may be assumed.
 * Rounding: every bound is a sum of < 30 terms of absolute value < 1000; double error < 1e-10; we demand value <= -DELTA with DELTA >= 1e-4.
 * usage: certify d eps cap delta maxcells
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static double d,eps,cap,delta; static long cells=0,leaves=0,maxcells; static double worst=-1e9; static int maxdepth=0;
static double xlnx(double t){return t<=0?0:t*log(t);}
static double gap(double l,double u){ /* max of chord minus a ln a on [l,u] */
  if(u<=l) return 0; double s=(xlnx(u)-xlnx(l))/(u-l); double a=exp(s-1); return xlnx(l)+s*(a-l)-xlnx(a);}
static double bound(const double*l,const double*u,int*feas){
  double V[80][5]; int nv=0;
  for(int f=0;f<5;f++)for(int m=0;m<16;m++){double v[5],s=0;int b=0;
    for(int i=0;i<5;i++)if(i!=f){v[i]=(m>>b&1)?u[i]:l[i];b++;s+=v[i];}
    v[f]=1-s; if(v[f]<l[f]-1e-12||v[f]>u[f]+1e-12)continue; if(v[f]<0)v[f]=0;
    for(int i=0;i<5;i++)V[nv][i]=v[i]; nv++;}
  if(!nv){*feas=0;return -1e9;} *feas=1;
  double c[5]={0,0,0,0,0}; for(int k=0;k<nv;k++)for(int i=0;i<5;i++)c[i]+=V[k][i]/nv;
  double x[5]; for(int i=0;i<5;i++){ if(c[i]<1e-9)c[i]=1e-9; x[i]=c[i]; }
  for(int it=0;it<400;it++){double ch=0,y[5];double S=x[0]+x[1]+x[2]+x[3]+x[4];
    for(int i=0;i<5;i++)y[i]=sqrt(x[i]*c[i]/(S-x[(i+1)%5]-x[(i+4)%5]));
    for(int i=0;i<5;i++){ch+=fabs(y[i]/x[i]-1);x[i]=y[i];} if(ch<1e-9)break;}
  for(int i=0;i<5;i++) if(!(x[i]>1e-30&&x[i]<1e30)){fprintf(stderr,"bad x\n");exit(3);}
  double S=x[0]+x[1]+x[2]+x[3]+x[4],Q=0; for(int i=0;i<5;i++)Q+=x[i]*(S-x[(i+1)%5]-x[(i+4)%5]);
  double lx[5];for(int i=0;i<5;i++)lx[i]=log(x[i]);
  double sl=0;for(int i=0;i<5;i++)sl+=l[i]*l[(i+1)%5];
  double c0=0.5*d*log(Q)+eps*log(1-2*sl),best=-1e9;
  for(int k=0;k<nv;k++){double g=c0;for(int i=0;i<5;i++)g+=(d-1)*xlnx(V[k][i])-d*V[k][i]*lx[i]; if(g>best)best=g;}
  return best;}
static void rec(const double*l,const double*u,int dep){
  if(++cells>maxcells){printf("FAIL: cell limit, box");for(int i=0;i<5;i++)printf(" [%.5f,%.5f]",l[i],u[i]);printf("\n");exit(1);}
  if(dep>400){printf("FAIL: depth limit, bound cannot be met near a0=%.6f a1=%.6f a2=%.6f a3=%.6f a4=%.6f\n",l[0],l[1],l[2],l[3],l[4]);exit(1);}
  if(dep>maxdepth)maxdepth=dep;
  for(int i=1;i<5;i++)if(u[0]<l[i])return; if(u[1]<l[4])return;   /* symmetry */
  int fe; double b=bound(l,u,&fe); if(!fe)return;
  if(b<=-delta){leaves++; if(b>worst)worst=b; return;}
  int j=0;double g=-1; for(int i=0;i<5;i++){double t=gap(l[i],u[i]); if(t>g){g=t;j=i;}}
  double m=0.5*(l[j]+u[j]); double a[5],z[5];
  for(int i=0;i<5;i++){a[i]=l[i];z[i]=u[i];} z[j]=m; rec(a,z,dep+1); z[j]=u[j];a[j]=m; rec(a,z,dep+1);}
int main(int c,char**v){ if(c<6)return 2; d=atof(v[1]);eps=atof(v[2]);cap=atof(v[3]);delta=atof(v[4]);maxcells=atol(v[5]);
  double l[5]={0,0,0,0,0},u[5]={cap,cap,cap,cap,cap}; rec(l,u,0);
  printf("CERTIFIED d=%g eps=%g cap=%g delta=%g: cells=%ld leaves=%ld depth=%d worst leaf bound=%.6f\n",d,eps,cap,delta,cells,leaves,maxdepth,worst); return 0;}
