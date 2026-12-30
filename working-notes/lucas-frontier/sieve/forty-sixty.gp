\\ PARI/GP 2.17. Run with gp -qf forty-sixty.gp.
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

  for(i=1,4,check(norm(R[i])==1 && norm(R[i]-1)==1,"units"));
  for(i=1,15,F=prod(j=1,4,[-1,c,c-1,b-1][j]^bittest(i,j-1));
    check(!#nfroots(K,x^2-F),"unit basis"));
  for(i=1,4,check(#nfroots(K,x^2-R[i]/c)==2,"common class"));
  forprime(p=2,5,if(K.disc%p==0,
    pp=idealprimedec(K,p);
    check(#pp==1,"multiple primes");
    check(pp[1][4]==if((p==3 || (n==20 && p==2)),2,1),"residue degree");
    if(pp[1][4]>1,check(!sum(j=0,p-1,idealval(K,c-j,pp[1])>0),"rational residue"))));
  for(j=1,#ts,
    T=ts[j];
    det0=T^3*(b-a)*(d-a)*(b-d);
    prs=Vec(idealfactor(K,det0)[,1]);

    if(!sum(i=1,#prs,prs[i][1]==2),prs=concat(prs,idealprimedec(K,2)));
    D=concat(S,apply(w->nfbasistoalg(K,bnfisprincipal(K,w)[2]),prs));
    print1(" twist ",j-1);
    bound(T*(a-b),T*(a-d),expected[j]))
}



\\ Adapted from working-notes/quartic/descent.gp.
\\ Fixed local abscissas in ascending powers of c.
{
inputs=[
[125, -544, 417, -30],
[15, -205/2, 205, -111],
[-27/4, 107/2, -503/4, 71],
[-112, 266, -156, 14],
[-440, 1406, -982, 83],
[908, -3016, 2074, -175],
[-360, 1460, -1130, 155],
[168, -711, 519, -23],
[-55/4, 109, -253, 147],
[3, 9, -10, -5],
[11, -29, -14, 35/2],
[15, -205/2, 205, -111],
[1579, -4840, 3301, -278],
[-1504, 6616, -4964, 424],
[173, -643, 320, 93],
[194, -725, 527, -21],
[-55/4, 109, -253, 147],
[-6, -7, -10, 3],
[-429, 1913, -1470, 122],
[-245, 724, -513, 43],
[-1504, 6616, -4964, 424],
[134, -611, 466, -43],
[-194, 797, -548, 0],
[45, -155, 30, 70],
[4, -17, 19, -5],
[-1158, 3963, -2622, 342],
[-9, -49, 283, -320],
[-5, -22, 24, 1],
[92, 123, 30, -16],
[-4, 3, 7, 7],
[-7, 11, -7, -10],
[8, 9, -9, 7],
[-7, 3, 5, -10],
[5, 11, 5, 2],
[-1460, 4009, -2474, 316],
[-1158, 3963, -2622, 342],
[8, -103, 315, -324],
[-11, 13, -5, 5],
[109, 69, 62, -20],
[2, 45, -8, -27],
[6, -40, 27, 4],
[-9, -7, 4, 7],
[-8, 5, -7, -7],
[-38, 9, -24, -3],
[20, -53, 31, -9],
[-1158, 3963, -2622, 342],
[12, -114, 317, -324],
[-15, 35, -26, 8],
[113, 58, 64, -20],
[-3/4, 1/2, 5/4, 1],
[1, 25, -29, -4],
[0, -5, 3, 7],
[30, 51, -53, -28],
[17, -217/4, 34, -3],
[-1, 16, -14, -3],
[-1158, 3963, -2622, 342],
[-9, -45, 272, -318],
[-8, -5, 4, 4],
[92, 127, 19, -14],
[3, -21/4, 0, -1],
[-5/2, 3/4, -7/4, 1/4],
[3, -7, 6, 9],
[37, 11, -23, -32],
[10, 1, -1, 1]
];
}
{
iferr(
pos=0;
P=y^4-12*y^3+19*y^2-8*y+1;u=Mod(y,P);
R=[u,64-257*u+188*u^2-16*u^3,8-35*u+34*u^2-3*u^3,-60+291*u-222*u^2+19*u^3];
run(20,P,R,[1,u,u-1],[1,1,2]);
P=y^4-8*y^3+14*y^2-7*y+1;u=Mod(y,P);
R=[u,-1+6*u-u^2,16-48*u+31*u^2-4*u^3,-7+41*u-30*u^2+4*u^3];
run(30,P,R,[u,u-1,-1,u*(1-u)],[2,2,1,1]);
check(pos==#inputs,"unused input");
print("All seven bounds verified."),failure,print(failure);quit(1))
}
