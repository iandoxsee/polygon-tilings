\\ PARI/GP 2.17. Computer-assisted proof draft. Ian Doxsee with extensive use of Astra 6.3.
\\ For admissible P,Q with Q = 2 mod 4, indices 23 and 46.
P=factor(polresultant(polcyclo(23,x),x^2-y*x+1,x))[1,1];
K=bnfinit(P);
g=11;
R=vector(g,j,Mod(2*polchebyshev(j,1,y/2),P));
S=concat([Mod(-1,P)],vector(g-1,i,1+sum(j=1,i,R[j])));
pi0=2-R[1];
D=concat(S,[Mod(2,P),pi0]);
bits(z)=Col(apply(u->(u<0),nfeltsign(K,z)));
check(ok,label)=if(!ok,error(label))
pr=idealprimedec(K,2)[1];
p3=idealprimedec(K,3)[1];
m3=nfmodprinit(K,p3);
bid=idealstar(K,idealpow(K,pr,3),1,2);
c=Mod(-y^9 + y^8 + 10*y^7 - 6*y^6 - 34*y^5 + 9*y^4 + 44*y^3 - 18*y - 4,P);
TW=vector(g,i,subst(lift(c),y,R[i]));
prep()={
 my(H=matconcat(vector(g,i,bits(S[i])))*Mod(1,2),w,v,b,good=List());
 check(K.index==1 && K.disc==23^10 && K.no==1 && bnfcertify(K),"class");
 check(pr[4]==g && p3[4]==g && norm(pi0)==23,"primes");
 check(matrank(H)==g && vecmin(apply(z->abs(norm(z)),S))==1 && vecmax(apply(z->abs(norm(z)),S))==1,"sign matrix");
 check(bits(c)==vector(g,k,k>5)~ && norm(c)==1,"fixed unit");
 check(norm(1+2*R[1])==-47^2 && nfeltissquare(K,-c*(1+2*R[1])),"rational center");
 for(i=0,g,for(j=0,1,
   w=lift(H^(-1)*vector(g,k,k>i)~);
   v=prod(k=1,g,S[k]^w[k]);b=(1+2*R[1])*v*pi0^j*Mod(1,4);
   if(b^(2^g-1)==1,listput(good,[i,j,1]));
   if(b^(2^g-1)==-1,listput(good,[i,j,-1]))));
 check(Vec(good)==[[5,0,-1],[5,1,1]],"cuts");
 print("class number ",K.no,", signature rank ",matrank(H),", surviving cuts ",Vec(good));
}
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/2^v,bid))))*Mod(1,2))
}
coords=[\
[6, 3, 0, 7, 7, 2, 1, 6, 4, 1, 2],\
[3, 6, 3, 7, 2, 7, 4, 7, 3, 7, 7],\
[6, 0, 7, 1, 7, 3, 1, 6, 2, 1, 5],\
[6, 7, 6, 3, 0, 0, 1, 7, 2, 5, 6],\
[3, 5, 7, 0, 0, 5, 6, 4, 4, 3, 1],\
[0, 1, 2, 2, 2, 5, 5, 1, 3, 3, 7],\
[6, 6, 3, 3, 5, 5, 1, 5, 6, 0, 3],\
[0, 2, 6, 6, 5, 5, 4, 3, 4, 6, 5],\
[0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0],\
[4, 3, 2, 5, 1, 5, 3, 2, 3, 2, 6],\
[4, 7, 1, 2, 4, 4, 6, 7, 7, 3, 3]];
localbasis(r,t) = {
 my(X,F,L=matconcat([concat(localclass(r*t),localclass(-r)),concat(localclass(r),localclass(r*(r-t)))]));
 for(j=1,#coords,
   X=Mod(Polrev(coords[j],y),P);if(j==9,X=1/(4*X^2));
   F=X*(X-r)*(X-t);
   check(F!=0 && nfislocalpower(K,pr,F,2),"local point");
   L=matconcat([L,concat(localclass(X),localclass(X-r))]));
 check(matrank(L)==13,"dyadic image");return(L)
}
bound(r,t) = {
  my(H=matconcat(vector(#D,j,bits(D[j]))),hr=bits(r),ht=bits(t),dif=bits(t-r));
  my(C=matrix(g,2*g),eqs,M,L);
  for(j=1,g,C[j,j]=(!hr[j] || dif[j]);C[j,j+g]=(hr[j] || ht[j]));
  eqs=C*matconcat([H,0;0,H])*Mod(1,2);
  check(#matker(eqs)==15,"real dimension");
  M=matconcat(vector(#D,j,localclass(D[j])));
  check(matsize(M)[1]==13,"local dimension");
  L=localbasis(r,t);
  eqs=matconcat([eqs;matker(L~)~*matconcat([M,0;0,M])]);
  check(#matker(eqs)==3,"descent");
  print("dimensions 26 -> 15 -> ",#matker(eqs),", rank <= 1")
}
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
 bit=binary(k);Pt=[X,Y,Mod(1,9)];
 for(i=2,#bit,Pt=dbl(Pt);if(bit[i],Pt=ad(Pt,[X,Y])));
 check(liftall(Pt[2]*Mod(1,3))!=0,"invalid coordinates");
 V=liftall(-Pt[1]*Pt[3]*Pt[2]^(3*(3^g-1)-1))/3;
 check(denominator(Vec(V))==1,"reduction");
 return([k,Vecrev(V,g)~*Mod(1,3),Y,V])
}
run()={
 my(inds=[1,2,4,9],a=R[1],b=R[2],d=R[4],e=R[9],u=prod(i=1,4,TW[inds[i]]),r=u*(a-b)*(e-d),t=u*(a-d)*(e-b),M=u*(e-b)*(e-d));
 my(pts=[-1/2,-1,0,99],L,X,h,der,C,z,dim);
 prep();
 check(abs(norm(r))==23^2 && abs(norm(t))==23^2 && abs(norm(r-t))==23^2,"good reduction");
 bound(r,t);
 A=-(r+t)*Mod(1,9);B=r*t*Mod(1,9);
 E=ellinit([0,nfmodpr(K,-(r+t),m3),0,nfmodpr(K,r*t,m3),0]);
 print("reduction group order ",ellcard(E));
 for(i=1,4,z=pts[i];X=if(z==99,M,M*(z-a)/(z-e));
   if(i==1,check(nfeltissquare(K,X*(X-r)*(X-t)),"global point"));
   h=logpt(X*Mod(1,9));C=h[3]^(3^g-2)*if(z==99,M*(e-a),M*(a-e)*(z-e)^(-2));
   der=Vecrev(liftall(C*Mod(1,3)),g)~*Mod(1,3);
   if(i==1,L=Mat(h[2]);check(matrank(L)==1,"global logarithm"));
   dim=matrank(matconcat([L,der,h[2]]));
   check(dim==2+(i>1),"log and tangent");
   print("t = ",if(z==99,"infinity",z)," order ",h[1]," dimension ",dim));
 print("twice-odd 23 / 46 certificate passed")
}
iferr(run(),fault,print(fault);quit(1))
