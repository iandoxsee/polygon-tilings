\\ Independent rank and congruence checks for the two unshifted curves.
{
for(i=1,2,
 a=if(i==1,4,-4);G=if(i==1,[5,3],[-4,8]);E=ellinit([0,a,0,-24,-24*a]);
 R=ellrank(E);T=elltors(E);Q=ellmul(E,G,2^i);
 if(R[1]!=1||R[2]!=1||T[1]!=2,error("rank or torsion"));
 if(Q[1]!=[7777/36,91528321/11696400][i],error("tangent"));
 for(n=1,40,
   U=ellmul(E,Q,n);X=numerator(U[1]);Z=denominator(U[1]);
   if(Z%36||valuation(Z,3)!=2*(i+valuation(n,3)),error("denominator"));
   if((valuation(X^2-1,3)>=valuation(Z,3))!=(i==1),error("invariant"));
   if(n<=13,
     B=ellxn(E,n);
     if(polcoeff(B[1],n*n-1)!=0||polcoeff(B[2],n*n-1)!=n*n,error("normalization"));
     if(denominator(Q[1])^(n*n)*subst(B[1],x,Q[1])!=X,error("numerator change"));
     if(denominator(Q[1])^(n*n)*subst(B[2],x,Q[1])!=Z,error("denominator change"))
   )
 );
 print("a=",a,", rank bounds ",[R[1],R[2]],", torsion ",T,", x=",Q[1],", 40 multiples and 13 normalized pairs passed");
)
}
