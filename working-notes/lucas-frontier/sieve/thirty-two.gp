\\ PARI/GP 2.17. Run with gp -qf thirty-two.gp.
\\ A failed assertion produces a GP error. Look for the final success line.
default(parisize,128000000);
check(ok,label) = if(!ok,error(label));
bits(z) = Col(apply(u->(u<0),nfeltsign(K,z)));
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/pie^v,bid))))*Mod(1,2))
}

localbasis(r,t,l) = {
  my(L=matrix(2*l,0),X,F,v,w);
  for(j=1,l,
    pos++; w=inputs[pos];
    check(#w==g,"wrong field degree");
    X=Mod(Polrev(w,y),K.pol);
    F=X*(X-r)*(X-t);
    check(F!=0 && nfislocalpower(K,pr,F,2),"invalid local point");
    check(localclass(F)==vector(l,k,Mod(0,2))~,"square class");
    v=concat(localclass(X),localclass(X-r));
    L=matconcat([L,v]));
  check(matrank(L)==l,"basis incomplete");
  return(L)
}

bound(r,t,expected) = {
  my(S=matconcat(vector(#D,j,bits(D[j]))),hr=bits(r),ht=bits(t),dif=bits(t-r));
  my(C=matrix(g,2*g),eqs,M,L,l);
  \\ At each real place use the signs on the bounded real component.
  for(j=1,g,C[j,j]=(!hr[j] || dif[j]);C[j,j+g]=(hr[j] || ht[j]));
  eqs=C*matconcat([S,0;0,S])*Mod(1,2);
  print1(" starting ",2*#D," real ",#matker(eqs));
  for(i=1,#prs,
    pr=prs[i];pie=D[g+i];
    check(idealhnf(K,pie)==idealhnf(K,pr),"prime generator");
    bid=idealstar(K,idealpow(K,pr,if(pr[1]==2,2*pr[3]+1,1)),1,2);
    M=matconcat(vector(#D,j,localclass(D[j])));
    l=matsize(M)[1];
    check(l==if(pr[1]==2,2+pr[3]*pr[4],2),"local dimension");
    L=localbasis(r,t,l);
    eqs=matconcat([eqs;matker(L~)~*matconcat([M,0;0,M])]);
    print1(" at ",pr[1]," ",#matker(eqs)));
  print(" rank <= ",#matker(eqs)-2);
  check(#matker(eqs)==2+expected,"rank certificate")
}

\\ The ordered roots agree with local.py, independent of root ordering in GP.
run(n,P,R,ts,expected) = {
  my(c=R[1],a=R[2],b=R[3],d=R[4],T,S,deg,pp,det0,F);
  g=4;K=bnfinit(P);
  check(bnfcertify(K) && K.no==1 && K.index==1,"integral basis or class group");
  check(#Set(R)==4 && prod(i=1,4,R[i]!=0),"roots");
  F=if(n==16,2*y^4-16*y^3+20*y^2-8*y+1,P);
  check(prod(j=1,4,subst(F,y,R[j])==0),"quartic roots");
  check(K.disc==if(n==16,2048,if(n==20,2000,if(n==24,2304,1125))),"discriminant");
  check(prod(i=1,4,vecsum(bits(R[i]))==0),"nonpositive root");
  print("L=",n," disc ",K.disc);
  S=concat([-1],K.fu);
  deg=matrank(matconcat(vector(4,i,bits(S[i])))*Mod(1,2));
  check(deg==if(n==16,4,3),"unit signatures");

  forprime(p=2,5,if(K.disc%p==0,
    pp=idealprimedec(K,p);
    check(#pp==1,"multiple primes");
    check(pp[1][4]==if((p==3 || (n==20 && p==2)),2,1),"residue degree");
    if(pp[1][4]>1,check(!sum(j=0,p-1,idealval(K,c-j,pp[1])>0),"rational residue"))));
  for(j=1,#ts,
    T=ts[j];
    det0=T^3*(b-a)*(d-a)*(b-d);
    prs=Vec(idealfactor(K,det0)[,1]);
    check(#prs==1 && prs[1][1]==2,"bad primes");
    if(!sum(i=1,#prs,prs[i][1]==2),prs=concat(prs,idealprimedec(K,2)));
    D=concat(S,apply(w->nfbasistoalg(K,bnfisprincipal(K,w)[2]),prs));
    print1(" twist ",j-1);
    bound(T*(a-b),T*(a-d),expected))
}


\\ Adapted from working-notes/quartic/descent.gp. Ascending powers of u.
{
inputs=[
 [6,3,31/4,4],[-18,32,-24,8],[128,-160,168,-208],
 [36,-53,-190,193],[-16,34,23,-16],[-72,-29,-106,89],
 [-23/2,-13,9/2,4],[128,-160,168,-208],[27,-34,5,24],
 [-10,-50,-30,-16],[2,4,-21/2,-8],[-2,16,-3,16]
];
}
{
iferr(
pos=0;
P=y^4-4*y^2+2;u=Mod(y,P);
c=u^2+u^3/2;a=u^2-u^3/2;b=4-5*u-u^2+3*u^3/2;d=4+5*u-u^2-3*u^3/2;
T=2*(1-c);
check(T*(a-1)*(b-1)*(d-1)==1,"negative twist");
check(idealprimedec(nfinit(P),5)[1][4]==4,"inert prime");
run(16,P,[c,a,b,d],[1,T],2);
check(pos==#inputs,"unused input");
print("Both rank bounds verified.")
, err, print(err);quit(1))
}