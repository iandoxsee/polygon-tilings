\\ PARI/GP 2.17. Run gp -s 512M -fq thirteen.gp and check final success line.
\\ The local descent uses the conventions of forty-sixty.gp.
check(ok,label)=if(!ok,error(label))
bits(z)=Col(apply(u->(u<0),nfeltsign(K,z)))
ref(c,z)=if(c==2,-3-2*z,if(c==3,z,1+c*z))
setup()={
 my(rs,sl,J,v);
 g=6;
 P=factor(polresultant(polcyclo(13,x),x^2-y*x+1,x))[1,1];
 K=nfinit(P);
 R=vector(6,j,Mod(2*polchebyshev(j,1,y/2),P));
 rs=vector(5,j,2*j+1);
 V=concat([-1],vector(g-1,i,1+sum(j=1,rs[i]\2,R[j])));
 check(#rs==g-1 && K.index==1 && K.disc==13^5,"field basis");
 check(prod(i=1,g,abs(norm(V[i]))==1),"unit");
 sl=matconcat(vector(g,i,bits(V[i])))*Mod(1,2);
 J=vector(6,i,i);
 check(sl==matrix(g,g,i,j,if(j==1,1,rs[j-1]*J[g+1-i]\13))*Mod(1,2),"sine signs");
 check(matrank(sl)==g,"unit signature rank");
 prs=concat(idealprimedec(K,2),idealprimedec(K,13));
 p7=idealprimedec(K,7)[1];m7=nfmodprinit(K,p7);
 check(#prs==2 && prs[1][4]==g && p7[4]==g,"inertness");
 D=concat(V,[Mod(2,P),2-R[1]]);
 check(norm(2-R[1])==13 && #nfroots(K,x^2-2-R[1])==2,"prime generator");
 check(abs(norm(1+R[1]))==1 && abs(norm(1-R[1]))==1,"reference");
 for(i=0,63,
   v=prod(j=1,g,V[j]^bittest(i,j-1));
   check(((v*Mod(1,4))^63==1)==(i==0),"dyadic injection"));
 print("Unit signature and dyadic ranks ",g,". Reference norms ",vector(5,j,norm(ref(j-2,R[1]))))
}
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/pie^v,bid))))*Mod(1,2))
}

localbasis(r,t,l) = {
 my(L=matrix(2*l,0),X,F,v);
 for(j=1,l,
   pos++;
   X=Mod(Polrev(Vec(digits(inputs[pos],8),-6),y),P);
   F=X*(X-r)*(X-t);
   check(F!=0 && nfislocalpower(K,pr,F,2),"bad local point");
   v=concat(localclass(X),localclass(X-r));
   L=matconcat([L,v]));
 check(matrank(L)==l,"incomplete local basis");
 return(L)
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
    L=localbasis(r,t,l);
    eqs=matconcat([eqs;matker(L~)~*matconcat([M,0;0,M])]);
    print1(" ",#matker(eqs))); print();
  return(#matker(eqs)-2)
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
 my(f=X*(X^2+A*X+B),Y,k,bit,Pt,V,F);
 F=nfmodpr(K,Mod(liftall(f),P),m7);
 check(issquare(F) && F!=0,"local nonsquare");
 Y=Mod(nfmodprlift(K,sqrt(F),m7),P)*Mod(1,49);
 Y=Y+(f-Y^2)*Y^(7^g-2)/2;
 check(Y^2==f,"hensel y");
 k=ellorder(E,[nfmodpr(K,Mod(liftall(X),P),m7),nfmodpr(K,Mod(liftall(Y),P),m7)]);
 bit=binary(k);Pt=[X,Y,Mod(1,49)];
 for(i=2,#bit,Pt=dbl(Pt);if(bit[i],Pt=ad(Pt,[X,Y])));
 check(liftall(Pt[2]*Mod(1,7))!=0,"invalid coordinates");
 V=liftall(-Pt[1]*Pt[3]*Pt[2]^(7^g-2))/7;
 check(denominator(Vec(V))==1,"reduction");
 return([k,Vecrev(V,g)~*Mod(1,7),Y])
}

test(c,rk,pts,k0)={
 my(a=R[1],b=R[2],d=R[3],e=R[4],u=prod(i=1,4,ref(c,R[i])),r=u*(a-b)*(e-d),t=u*(a-d)*(e-b),M=u*(e-b)*(e-d),L=matrix(g,0),X,h,der,C,z,logs=vector(8),ders=vector(8),ks=vector(8),dims);
 A=-(r+t)*Mod(1,49);B=r*t*Mod(1,49);
 E=ellinit([0,nfmodpr(K,-(r+t),m7),0,nfmodpr(K,r*t,m7),0]);
 print("c=",c);
 check(abs(norm(u))==1,"twist");
 for(i=1,4,for(j=i+1,4,
   check(abs(norm(R[i]-R[j]))==13,"bad support")));
 check(bound(r,t)==rk,"rank bound");
 check(#pts==8 && #Set(apply(v->if(v==99,99,lift(v*Mod(1,7))),pts))==8 && setsearch(Set(pts),99),"residue discs");
 for(i=1,8,z=pts[i];X=if(z==99,M,M*(z-a)/(z-e));
   if(i<=k0,check(#nfroots(K,x^2-X*(X-r)*(X-t))==2,"global center"));
   h=logpt(X*Mod(1,49));C=h[3]^(7^g-2)*if(z==99,M*(e-a),M*(a-e)*(z-e)^(-2));
   der=Vecrev(liftall(C*Mod(1,7)),g)~*Mod(1,7);
   logs[i]=h[2];ders[i]=der;ks[i]=h[1];
   if(i<=k0,L=matconcat([L,h[2]])));
 print(" centers ",pts," orders ",ks);
 if(abs(c)==1,
   X=M*(-R[1]-R[2]+(c==1)*R[3]-R[5]);
   check(#nfroots(K,x^2-X*(X-r)*(X-t))==2,"extra global point");
   h=logpt(X*Mod(1,49));L=matconcat([L,h[2]]);
   print(" auxiliary point order ",h[1]));
 check(matrank(L)==rk,"global directions");
 dims=vector(8,i,matrank(matconcat([L,ders[i],logs[i]])));
 print(" dimensions ",dims);
 check(dims==vector(8,i,rk+1+(i>k0)),"transversality")
}
{
inputs=[
213287,64091,257298,98884,59335,158929,163333,170689,
17928,190473,132420,120039,71481,176706,18655,121876,
90824,232224,235841,30544,239552,60952,51875,246990,
157713,237401,106624,14886,240004,11468,8565,30972,
148771,260831,191520,228240,175360,200152,93300,198442];
pos=0;
iferr(
setup();
test(-1,2,[1,-1,0,99,2,-2,3,-3],1);
test(0,2,[99,2,-2,0,1,-1,3,-3],3);
test(1,2,[-1,1,0,99,2,-2,3,-3],1);
test(2,1,[-3/2,1,-1,0,99,3,-2,-3],1);
test(3,1,[0,1,-1,2,99,3,-2,-3],1);
check(pos==#inputs,"unused point");
print("All five rank and logarithm tests passed."),
failure,print(failure);quit(1))
}
