\\ Index 44/52. Run gp -s 128M -fq two-primes.gp. Check for the final success line.
\\ Local descent adapted from forty-sixty.gp. The 3-adic comparison is independent.
check(ok,label) = if(!ok,error(label));
bits(z) = Col(apply(u->(u<0),nfeltsign(K,z)));
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/pie^v,bid))))*Mod(1,2))
}
localbasis(r,t,l) = {
  my(L=matrix(2*l,0),X,F,v,w);
  for(j=1,l,
    pos++; X=Mod(Polrev(inputs[pos],y),K.pol);
    F=X*(X-r)*(X-t);
    check(F!=0 && nfislocalpower(K,pr,F,2),"invalid local point");
    v=concat(localclass(X),localclass(X-r));
    w=matconcat([L,v]);
    L=w);
  check(matrank(L)==l,"basis incomplete");
  return(L)
}
bound(r,t) = {
  my(S=matconcat(vector(#D,j,bits(D[j]))),hr=bits(r),ht=bits(t),dif=bits(t-r));
  my(C=matrix(g,2*g),eqs,M,L,l);
  for(j=1,g,C[j,j]=(!hr[j] || dif[j]);C[j,j+g]=(hr[j] || ht[j]));
  eqs=C*matconcat([S,0;0,S])*Mod(1,2);
  print1(" local dimensions ",#matker(eqs));
  for(i=1,#prs,
    pr=prs[i];pie=D[g+i];
    check(idealhnf(K,pie)==idealhnf(K,pr),"prime generator");
    bid=idealstar(K,idealpow(K,pr,if(pr[1]==2,2*pr[3]+1,1)),1,2);
    M=matconcat(vector(#D,j,localclass(D[j])));
    l=matsize(M)[1];
    check(l==if(pr[1]==2,2+pr[3]*pr[4],2),"local dimension");
    L=localbasis(r,t,l);
    eqs=matconcat([eqs;matker(L~)~*matconcat([M,0;0,M])]);
    print1(" ",#matker(eqs))); print();
  return(#matker(eqs)-2)
}
setup(ell) = {
 g=(ell-1)/2;
 F=polcyclo(ell,'x);
 P=polresultant(F,x^2-(2-y)*x+1,x);
 P=factor(P)[1,1];
 K=bnfinit(P);
 check(bnfcertify(K) && K.no==1 && K.index==1,"field");
 R=vector(g,j,Mod(2-polchebyshev(j,1,(2-y)/2)*2,P));
 S=concat([-1],K.fu);
 print("p=",ell," poly=",P," degree ",g," signs ",matrank(matconcat(vector(g,i,bits(S[i])))*Mod(1,2)));
 check(matrank(matconcat(vector(g,i,bits(S[i])))*Mod(1,2))==g,"signature rank");
 check(prod(i=1,g,norm(1-R[i])==1 && norm(R[i])==ell && #nfroots(K,x^2-(4-R[i]))==2 && #nfroots(K,x^2-R[i]/R[1])==2),"root classes");
 prs=concat(idealprimedec(K,2),idealprimedec(K,ell));
 D=concat(S,apply(w->nfbasistoalg(K,bnfisprincipal(K,w)[2]),prs));
}
dpsi(n)={
 my(m=n\2,v);
 if(W[n+1]!=0,return(W[n+1]));
 if(n<5,return(W[n+1]));
 if(n%2,v=dpsi(m+2)*dpsi(m)^3-dpsi(m-1)*dpsi(m+1)^3,
       v=dpsi(m)*(dpsi(m+2)*dpsi(m-1)^2-dpsi(m-2)*dpsi(m+1)^2)*invY);
 W[n+1]=v;return(v)
}
traceX(k,xx,yy,a,b)={
 my(X=xx*Mod(1,27),V,phi,om);
 Y=yy*Mod(1,27);invY=Mod(1,27)*(1/(2*yy));
 W=vector(k+8);
 W[1]=0;W[2]=1;W[3]=2*Y;
 W[4]=3*X^4+4*a*X^3+6*b*X^2-b^2;
 W[5]=2*Y*(2*X^6+4*a*X^5+10*b*X^4-10*b^2*X^2-4*a*b^2*X-2*b^3);
 phi=X*dpsi(k)^2-dpsi(k-1)*dpsi(k+1);
 om=(dpsi(k+2)*dpsi(k-1)^2-dpsi(k-2)*dpsi(k+1)^2)*invY/2;
 V=liftall(-phi*dpsi(k)*(1/Mod(liftall(om),P)));
 return(Mod(V/3,P));
}

analyze(ell,j,c,expected,k0)={
 my(r=R[1],s=R[j],b=r+s,f=r*s,T=if(c,(1-r)*(1-s),1),A=-T*b,B=T^2*f,G=if(c,[T,T^2],[4,nfroots(K,x^2-4*(4-r)*(4-s))[1]]),v,l,k,H,vv,d,collision=0,Z);
 print("p=",ell," j=",j," case ",c);
 check(abs(norm(r-s))==ell && norm(T)==1,"bad support");
 check(bound(T*r,T*s)==expected,"rank bound");
 l=idealprimedec(K,3);
 k=lcm(vector(#l,i,ellcard(ellinit([0,nfmodpr(K,A,l[i]),0,nfmodpr(K,B,l[i]),0]))));
 check(k==k0 && G[2]^2==G[1]*(G[1]^2+A*G[1]+B),"point or order");
 print(" k=",k," G=",G);
 v=traceX(k,G[1],G[2],A,B);
 vv=[v];
 if(expected==2,
    H=[T*(f-b),T*(-3*b^2+28*b-52)];
    check(H[2]^2==H[1]*(H[1]^2+A*H[1]+B),"second point");
    vv=concat(vv,[(traceX(k,H[1],H[2],A,B)-v)/3]));
 for(i=1,#vv,check(denominator(Vec(lift(vv[i])))%3!=0,"log divisibility"));
 print(" direction lifts ",vv);
 for(w=1,3^#vv-1,
    v=sum(i=1,#vv,vv[i]*(w\3^(i-1)%3))*Mod(1,3);
    check(liftall(v)!=0,"dependent directions");
    for(i=1,3,
       d=liftall(v^2*T*[1,f,1-b+f][i]);
       if(d==1,collision++;check(expected==2 && i==1 && w<=2,"unexpected tangency"))));
 check(collision==if(expected==2,2,0),"collision count");
 if(expected==2,
    for(i=0,2,for(m0=0,1,
      Z=Mod(1,9)*(vv[1]+3*A*vv[1]^3+3*i*vv[2]);
      d=liftall(Z^2*T*(1-3*m0*b));
      print(" second digit ",i," ",m0," gives ",d);
      check(poldegree(d,y)>0,"rational scalar"))))
}
{
inputs=[
[15, 10, 3, 9, 10],
[9/4, 3, 2, 2, 1],
[3, 0, 3, 3, 6],
[12, 7, 8, 4, 5],
[6, 0, 7, 7, 6],
[13/4, 11/4, 15/4, 2, 13/4],
[3, 12, 5, 11, 8],
[11, 0, 3, 15, 6],
[11, 12, 13, 15, 7],
[1/4, 3/4, 5/2, 15/4, 5/2],
[2, 1, 0, 0, 13/4],
[9, 0, 15, 2, 8],
[10, 0, 8, 7, 7],
[15, 11, 3, 12, 0],
[6, 6, 5, 1, 13],
[3, 10, 2, 9, 14],
[0, 0, 3, 5, 12],
[11, 1, 13, 13, 2],
[12, 13, 6, 5, 13, 11],
[4, 3, 15, 14, 2, 0],
[10, 13, 11, 6, 0, 4],
[10, 7, 1, 6, 2, 0],
[14, 15, 3, 8, 12, 2],
[10, 9, 9, 10, 4, 12],
[8, 13, 13, 2, 8, 4],
[13, 15, 12, 5, 5, 13],
[0, 14, 8, 7, 14, 14],
[0, 13, 14, 15, 6, 2],
[8, 15, 2, 13, 11, 1],
[0, 6, 2, 11, 6, 13],
[15, 4, 0, 9, 1, 15],
[14, 2, 5, 2, 13, 0],
[11/4, 3/4, 5/4, 15/4, 7/4, 15/4],
[1, 2, 11, 9, 0, 10],
[11, 0, 7, 6, 0, 10],
[2, 5/4, 13/4, 1, 7/2, 3/4],
[13, 13, 1, 12, 5, 0],
[13, 1, 6, 14, 3, 7]
];
pos=0;
iferr(
 setup(11);
 analyze(11,2,0,1,248);
 analyze(11,3,1,1,240);
 setup(13);
 analyze(13,3,0,1,32);
 analyze(13,5,1,2,24);
 check(pos==#inputs,"unused witness");
 print("All four rank and tangent tests passed."),
 failure,print(failure);quit(1))
}
