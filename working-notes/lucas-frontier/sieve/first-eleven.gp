\\ PARI/GP 2.17, gp -fq first-eleven.gp. Derived from forty-sixty.gp.
\\ Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted.
check(ok,label)=if(!ok,error(label))
P=factor(polresultant(polcyclo(11,x),x^2-y*x+1,x))[1,1];
K=bnfinit(P);
g=5;
R=vector(5,j,Mod(2*polchebyshev(j,1,y/2),P));
S=concat([-1],K.fu);
prs=concat(idealprimedec(K,2),idealprimedec(K,11));
D=concat(S,[Mod(2,P),2-R[1]]);
bits(z) = Col(apply(u->(u<0),nfeltsign(K,z)));
print("sign ",matrank(matconcat(vector(g,i,bits(S[i])))*Mod(1,2)));
print("prs ",apply(p->[p[1],p[3],p[4]],prs))

check(K.no==1 && bnfcertify(K) && K.index==1 && K.disc==11^4,"field data");
check(#prs==2 && prs[1][4]==5 && prs[2][3]==5,"bad places");
check(matrank(matconcat(vector(g,i,bits(S[i])))*Mod(1,2))==5,"signatures");
check(prod(j=1,5,norm(1+R[j])^2==1 && norm(1-R[j])^2==1),"reference units");
classify()={
 my(cnt=0,w=vector(3),T,z,V,B);
 for(m=0,31,T=prod(j=1,5,S[j]^bittest(m,j-1));
  B=bits(T);
  if(sum(j=1,4,B[j]!=B[j+1])>1,next);
  forstep(sgn=-1,1,2,for(h=0,2,for(q=0,7,if((h%2)+(q%2),
    z=h^2-2*q-sgn*q*R[1];
    for(k=0,1,if(nfislocalpower(K,prs[1],11^k*T*z,2),
      cnt++;
      V=select(c->(#nfroots(K,x^2-T*(1+c*R[1])) || #nfroots(K,x^2+T*(1+c*R[1]))),[-1,0,1]);
      check(#V==1,"unknown class");w[V[1]+2]++)))))));
 print("survivors ",cnt," by twist ",w)
}
classify();
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/pie^v,bid))))*Mod(1,2))
}
inputs=[[6, 2, 2, 7, 4],[7, 6, 7, 7, 7],[2, 3, 2, 0, 1],[3, 3, 7, 0, 7],[7, 3, 0, 1, 1],[4, 4, 2, 1, 0],[7, 7, 0, 0, 4],[6, 7, 3, 4, 1],[2, 0, 5, 1, 7],[2, 7, 6, 2, 2],[4, 2, 5, 3, 5],[1, 7, 3, 4, 3],[4, 3, 0, 4, 7],[1, 4, 7, 5, 1],[7, 6, 0, 3, 0]];pos=0;

localbasis(r,t,l) = {
 my(L=matconcat([concat(localclass(r*t),localclass(-r)),concat(localclass(r),localclass(r*(r-t)))]),X,F);
 for(i=1,5,
  pos++; X=Mod(Polrev(inputs[pos],y),P);
  F=X*(X-r)*(X-t);
  check(F!=0 && nfislocalpower(K,pr,F,2),"local point");
  L=matconcat([L,concat(localclass(X),localclass(X-r))]));
 check(matrank(L)==l && l==7,"local basis");return(L)
}
bound(r,t) = {
  my(S=matconcat(vector(#D,j,bits(D[j]))),hr=bits(r),ht=bits(t),dif=bits(t-r));
  my(C=matrix(g,2*g),eqs,M,L,l);
  for(j=1,g,C[j,j]=(!hr[j] || dif[j]);C[j,j+g]=(hr[j] || ht[j]));
  eqs=C*matconcat([S,0;0,S])*Mod(1,2);
  print1(" local dimensions ",#matker(eqs));
  for(i=1,1,
    pr=prs[i];pie=D[g+i];
    check(idealhnf(K,pie)==idealhnf(K,pr),"prime generator");
    bid=idealstar(K,idealpow(K,pr,if(pr[1]==2,2*pr[3]+1,1)),1,2);
    M=matconcat(vector(#D,j,localclass(D[j])));
    l=matsize(M)[1];
    check(l==if(pr[1]==2,2+pr[3]*pr[4],2),"local dimension");
    L=localbasis(r,t,l);if(L==1,return(99));
    eqs=matconcat([eqs;matker(L~)~*matconcat([M,0;0,M])]);
    print1(" ",#matker(eqs))); print();
  return(#matker(eqs)-2)
}
p3=idealprimedec(K,3)[1];
m3=nfmodprinit(K,p3);
check(ok,label)=if(!ok,error(label))
dbl(Pt)={
 my(x0=Pt[1],y0=Pt[2],z0=Pt[3],slope=3*x0^2+2*A*x0*z0^2+B*z0^4,shift=4*x0*y0^2,nz=2*y0*z0,nx=slope^2-2*shift-A*nz^2);
 return([nx,slope*(shift-nx)-8*y0^4,nz])
}
ad(Pt,Q)={
 my(x0=Pt[1],y0=Pt[2],z0=Pt[3],d=Q[1]*z0^2-x0,e=Q[2]*z0^3-y0,nz=d*z0,nx=e^2-A*nz^2-d^2*(x0+Q[1]*z0^2));
 return([nx,e*(x0*d^2-nx)-y0*d^3,nz])
}
logpt(X)={
 my(f=X*(X^2+A*X+B),Y,k,bit,Pt,V,F,d,df);
 F=nfmodpr(K,Mod(liftall(f),P),m3);
 check(issquare(F) && F!=0,"local nonsquare");
 Y=f^((3^g+1)/4);
 Y=Y+(f-Y^2)*Y^(3^g-2)/2;
 Y=Y+(f-Y^2)*Y^(3^g-2)/2;check(Y^2==f,"hensel y");
 k=ellorder(E,[nfmodpr(K,Mod(liftall(X),P),m3),nfmodpr(K,Mod(liftall(Y),P),m3)]);
 bit=binary(k);Pt=[X,Y,Mod(1,27)];
 for(i=2,#bit,Pt=dbl(Pt);if(bit[i],Pt=ad(Pt,[X,Y])));
 check(liftall(Pt[2]*Mod(1,3))!=0,"invalid coordinates");
 V=liftall(-Pt[1]*Pt[3]*Pt[2]^(9*(3^g-1)-1))/3;
 check(denominator(Vec(V))==1,"reduction");
 return([k,Vecrev(V,g)~*Mod(1,3),Y,V])
}
test(inds,c)={
 my(a=R[inds[1]],b=R[inds[2]],d=R[inds[3]],e=R[inds[4]],u=prod(i=1,4,if(c==0,1,1+c*R[inds[i]])),r=u*(a-b)*(e-d),t=u*(a-d)*(e-b),M=u*(e-b)*(e-d),pts=if(c==0,[99,-2,2,0],[-c,c,0,99]),k0=if(c==0,2,1),v0,kx,L=matrix(g,0),X,h,der,C,v,z);
 A=-(r+t)*Mod(1,27);B=r*t*Mod(1,27);
 E=ellinit([0,nfmodpr(K,-(r+t),m3),0,nfmodpr(K,r*t,m3),0]);

 print(inds," c=",c);
 check(abs(norm(r*t*(r-t)))==11^6,"bad reduction");
 check(bound(r,t)==k0,"descent");
 check(p3[4]==5 && K.disc%3!=0,"inert at three");
 for(i=1,4,z=pts[i];X=if(z==99,M,M*(z-a)/(z-e))*Mod(1,27);
  h=logpt(X);C=h[3]^(3^g-2)*if(z==99,M*(e-a),M*(a-e)*(z-e)^(-2));
  der=Vecrev(liftall(C*Mod(1,3)),g)~*Mod(1,3);

  if(i==1,v0=h[4];kx=h[1]);
  if(i<=k0,L=matconcat([L,h[2]]);check(matrank(L)==i,"log rank"));
  print(" z=",z," order ",h[1]," parameter/3 ",h[4]," derivative ",lift(der));
  if((c==0 && z) || (c!=0 && z==-c),
    check(#nfroots(K,x^2-if(z==99,M,M*(z-a)/(z-e))*if(z==99,M-r,M*(z-a)/(z-e)-r)*if(z==99,M-t,M*(z-a)/(z-e)-t))==2,"global point");
    if(c==0 && i==1,firstder=der;next);
    check(matrank(matconcat([L,der]))==k0+1,"tangent at center");
    if(c==0 && i==2,check(matrank(matconcat([L,firstder]))==3,"first tangent")),
    if(c==1 && z==99,
     check(kx==120 && h[1]==120 && denominator(Vec((v0+h[4])/3))==1,"order or alignment");
     v=Vecrev((v0+h[4])/3,g)~*Mod(1,3);
     print(" correction ",lift(v));
     check(matrank(matconcat([L,der,v]))==3,"second digit"),
     check(matrank(matconcat([L,der,h[2]]))==k0+2,"noncentral disc"))))
}
for(i=-1,1,test([1,2,3,4],i))
check(pos==15,"unused data");
print("All checks completed.");
