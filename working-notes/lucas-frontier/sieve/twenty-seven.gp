\\ PARI/GP 2.17. Run gp -s 512M -fq twenty-seven.gp and check final success line.
\\ The local descent uses the conventions of forty-sixty.gp.
check(ok,label)=if(!ok,error(label))
bits(z)=Col(apply(u->(u<0),nfeltsign(K,z)))
setup()={
 my(rs,sl,sw,J,cl,v,w,z);
 g=9;
 P=factor(polresultant(polcyclo(27,x),x^2-y*x+1,x))[1,1];
 K=nfinit(P);
 R=vector(13,j,Mod(2*polchebyshev(j,1,y/2),P));
 rs=select(j->j%3!=0,vector(13,j,2*j+1));
 V=concat([-1],vector(g-1,i,1+sum(j=1,rs[i]\2,R[j])));
 check(#rs==g-1 && K.index==1,"field basis");
 check(prod(i=1,g,abs(norm(V[i]))==1),"unit");
 sl=matconcat(vector(g,i,bits(V[i])))*Mod(1,2);
 J=select(j->j%3!=0,vector(13,i,i));
 check(sl==matrix(g,g,i,j,if(j==1,1,rs[j-1]*J[g+1-i]\27))*Mod(1,2),"sine signs");
 check(matrank(sl)==g,"unit signature rank");
 prs=concat(idealprimedec(K,2),idealprimedec(K,3));
 p5=idealprimedec(K,5)[1];m5=nfmodprinit(K,p5);
 check(#prs==2 && prs[1][4]==g && p5[4]==g,"inertness");
 D=concat(V,[Mod(2,P),2-R[1]]);
 check(norm(2-R[1])==3 && #nfroots(K,x^2-2-R[1])==2,"prime generator");
 check(abs(norm(1+R[1]))==3 && abs(norm(1-R[1]))==1,"reference");
 \\ Exclude the twice-odd case by testing all signs at the unique dyadic place.
 sw=sl^(-1);
 forstep(ss=-1,1,2,for(n=0,g,for(e=0,1,
  cl=vector(g,i,if(ss==1,i>g-n,i<=n))~;
  w=sw*cl;
  v=prod(i=1,g,V[i]^lift(w[i]));
  z=(1+2*R[1])*v*(2-R[1])^e*Mod(1,4);
  check(z^(2^g-1)!=1,"exceptional dyadic class"))));
 print("Unit signature rank ",g," dyadic candidates tested ",4*(g+1))
}
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/pie^v,bid))))*Mod(1,2))
}

localbasis(r,t,l) = {
 my(L=matrix(2*l,0),X,F,v);
 for(j=1,l,
   pos++;
   X=Mod(Polrev(Vec(digits(inputs[pos],8),-9),y),P);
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
 my(f=X*(X^2+A*X+B),Y,k,bit,Pt,V,F,d,df);
 F=nfmodpr(K,Mod(liftall(f),P),m5);
 check(issquare(F) && F!=0,"local nonsquare");
 Y=Mod(nfmodprlift(K,sqrt(F),m5),P)*Mod(1,25);
 Y=Y+(f-Y^2)*Y^(5^g-2)/2;
 check(Y^2==f,"hensel y");
 k=ellorder(E,[nfmodpr(K,Mod(liftall(X),P),m5),nfmodpr(K,Mod(liftall(Y),P),m5)]);
 bit=binary(k);Pt=[X,Y,Mod(1,25)];
 for(i=2,#bit,Pt=dbl(Pt);if(bit[i],Pt=ad(Pt,[X,Y])));
 check(liftall(Pt[2]*Mod(1,5))!=0,"invalid coordinates");
 V=liftall(-Pt[1]*Pt[3]*Pt[2]^(5^g-2))/5;
 check(denominator(Vec(V))==1,"reduction");
 return([k,Vecrev(V,g)~*Mod(1,5),Y])
}
test(inds,c,rk)={
 my(a=R[inds[1]],b=R[inds[2]],d=R[inds[3]],e=R[inds[4]],u=prod(i=1,4,if(c==0,1,1+c*R[inds[i]])),r=u*(a-b)*(e-d),t=u*(a-d)*(e-b),M=u*(e-b)*(e-d),pts=if(c==0,[99,2,-2,0,1,-1],[-c,c,0,99,2,-2]),k0=if(c==0,3,1),L=matrix(g,0),X,h,der,C,v,z,logs=vector(6),ders=vector(6),ks=vector(6),dim);
 A=-(r+t)*Mod(1,25);B=r*t*Mod(1,25);
 E=ellinit([0,nfmodpr(K,-(r+t),m5),0,nfmodpr(K,r*t,m5),0]);
 print(inds," c=",c);
 check(abs(norm(u))==if(c==1,81,1),"twist");
 for(i=1,4,for(j=i+1,4,
   check(#idealfactor(K,R[inds[i]]-R[inds[j]])[,1]==1 &&
    idealval(K,R[inds[i]]-R[inds[j]],prs[2])>0,"bad support")));
 check(bound(r,t)==rk,"rank bound");
 for(i=1,6,z=pts[i];X=if(z==99,M,M*(z-a)/(z-e))*Mod(1,25);
  h=logpt(X);C=h[3]^(5^g-2)*if(z==99,M*(e-a),M*(a-e)*(z-e)^(-2));
  der=Vecrev(liftall(C*Mod(1,5)),g)~*Mod(1,5);

  logs[i]=h[2];ders[i]=der;ks[i]=h[1];
  if(i<=k0,L=matconcat([L,h[2]])));
 check(matrank(L)==rk,"global directions");
 print(" centers ",pts," orders ",ks);
 for(i=1,6,
   dim=matrank(matconcat([L,ders[i],logs[i]]));
   print(" center ",pts[i]," dimension ",dim);
   if(i<=k0,check(dim==rk+1,"central tangency"),
       check(dim==rk+2,"off-center tangency")))
}
{
inputs=[
56760723,47867031,45689343,80924124,17379424,88777470,120430660,40510064,118780360,32742627,43079782,
4811710,73058624,60377713,90013779,92986688,127249358,108068054,55705074,31587234,55172418,90150433,
108268729,50085261,63124155,222739,106517742,90878565,131785042,73040515,53895910,43132830,87932398];
pos=0;
iferr(
setup();
test([1, 2, 4, 11],-1,1);
test([1, 2, 4, 8],0,3);
test([1, 2, 4, 8],1,1);
check(pos==#inputs,"unused point");
print("All three rank and logarithm tests passed."),
failure,print(failure);quit(1))
}
