\\ Independent checks for the index-36 genus-two calculation.
\\ Run gp -fq cross_thirty_six.gp with PARI/GP 2.17.
\\ Uses ellxn and elliptic logarithms directly, without the Taylor table
\\ or the division-polynomial recursions of audit_thirty_six.py.
\\ The sieve enumerates the full joint modulus in a single pass.

check36(b)=if(!b,error("Index 36 check failed"));
ep=[0,0,0,-3,-1];eq=[0,9,0,18,9];
E=ellinit(ep); F=ellinit(eq);
A=ellxn(E,7)[1];B=ellxn(F,9)[1];
check36(pollead(A)==1 && polcoeff(A,48)==0);
check36(pollead(B)==1 && polcoeff(B,80)==0);
lb(v)=log(v+O(5^12));
ll(G,k,P)=ellpadiclog(G,5,4,ellmul(G,P,k))/k;
\\ lc computes L modulo 25 for projective input [a:b] primitive at 5.
lc(U,k,a,b)=-lb(if(b,b^(k*k)*subst(U,x,a/b),1))/(2*k*k);
mm=ll(E,7,[-1,1]);nn=ll(F,9,[-3,3]);
d=lc(A,7,-1,1)+lb(2)/4; e=lc(B,9,-3,1)+lb(3)/3;
gval=[lift(mm/5)%5,lift(nn/5)%5,lift(d/5)%5,lift(e/5)%5];
check36(gval==[2,4,2,3]);
print("Generator log and height residues ",gval);
rows=List();
{
for(o=0,2,
 for(j=0,4,
  if(o,
   t=o+5*j; y=sqrt(t^6-6*t^4+9*t^2-3+O(5^28)); if(lift(y)%5!=1,y=-y);
   a=t^2-2;b=1;c=-3;f=t^2;
   m=ll(E,7,[a,y])/mm;n=ll(F,9,[c/f,3*y/t^3])/nn,
   z=5*j; y=sqrt(1-6*z^2+9*z^4-3*z^6+O(5^28));if(lift(y)%5!=1,y=-y);
   a=1-2*z^2;b=z^2;c=-3*z^2;f=1;
   m=if(z,ll(E,7,[a/b,y/z^3])/mm,0);n=if(z,ll(F,9,[c,3*y])/nn,0)
  );
  for(v=1,3,u=[1/4,0,-1/3][v];
   r=lc(A,7,a,b)-lc(B,9,c,f)+u*lb(2)-lb(3)/3-d*m*m+e*n*n;
   check36(padicprec(r,5)>=2);
   if(valuation(r,5)>=2,listput(rows,[o,u,j,lift(m)%5,lift(n)%5]))
  )
 )
)
}
print("Admissible [center (0 is infinity), u, j, m, n] ",Vec(rows));
check36(#rows==10);

\\ Check saturation over small finite fields via generators of E(F_p).
{
for(i=1,2,for(j=1,4,
 l=[2,3,5,7][j]; p=[[17,19,17,5],[17,5,11,23]][i][j];
 C=ellinit([ep,eq][i],p); gens=ellgroup(C,,1)[3];
 x0=Mod([[-1,1],[-3,3]][i],p);tors=if(i==2,[[0],[0,3],[0,-3]],[[0]]);
 span=Set([[0]]);
 for(z=1,#gens,
  span=Set(concat(vector(ellorder(C,gens[z]),w,vector(#span,k,elladd(C,span[k],ellmul(C,gens[z],l*w))))))
 );
 check36(#span==prod(k=1,#ellgroup(C),ellgroup(C)[k]/gcd(l,ellgroup(C)[k]))); for(v=1,#tors,check36(!setsearch(span,ellsub(C,x0,tors[v]))))
))
}
print("Eight saturation checks passed");

mods=[5,11,17,19];
EE=vector(4,k,ellinit(ep,mods[k]));
FF=vector(4,k,ellinit(eq,mods[k]));
P=vector(4,k,vector(210,h,ellmul(EE[k],[-1,1],h-1)));
Q=vector(4,k,vector(180,h,vector(3,w,elladd(FF[k],ellmul(FF[k],[-3,3],h-1),ellmul(FF[k],[0,3],w-1)))));
check36(vector(4,k,[ellorder(EE[k],[-1,1]),ellorder(FF[k],[-3,3])])==[[7,9],[7,15],[10,12],[6,12]]);
\\ Necessary conditions on the two x coordinates. Infinity gives x_2=0,
\\ and t=0 gives x_1=-2. Otherwise x_1+2 is a square and x_2(x_1+2)=-3.
compatible(a,b)=if(#a==1,#b==2&&b[1]==0,if(a[1]==-2,#b==1,#b==2&&issquare(a[1]+2)&&b[1]*(a[1]+2)==-3));
H=Map();
{
for(m=0,209,for(n=0,179,for(w=0,2,
 c=if(m%7==1&&(n+3*w)%9==1,1,if(m%7==5&&(n+3*w)%9==2,2,if(m%7==0&&(n+3*w)%9==3,0,-1)));
 if(c>=0&&prod(k=2,4,compatible(P[k][1+m],Q[k][1+n][1+w])),
  a=[c,m%5,n%5];
  mapput(H,a,if(mapisdefined(H,a),mapget(H,a)+1,1))
 )
)))
}
kept=List();
{
for(i=1,#rows,
 a=rows[i]; ind=[a[1],a[4],a[5]];
 if(mapisdefined(H,ind),listput(kept,[a[1],a[2],a[3],mapget(H,ind)]))
)
}
check36(Vec(kept)==[[0,-1/3,0,2],[1,1/4,0,2],[2,0,0,2]]);
print("Survivors [center, u, j, number of lifts] ",Vec(kept));
