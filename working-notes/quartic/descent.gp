\\ PARI/GP 2.17. Run with gp -qf descent.gp.
\\ A failed assertion produces a GP error. Look for the final success line.
default(parisize,128000000);
check(ok,label) = if(!ok,error(label));
bits(z) = Col(apply(u->(u<0),nfeltsign(K,z)));
localclass(z) = {
  my(v=idealval(K,z,pr));
  return(Col(concat([v],Vec(ideallog(K,z/pie^v,bid))))*Mod(1,2))
}

\\ Fixed local abscissas in descending power-basis order. The grouping
\\ follows the curve order in allrows(), then the prime order in bound().
samples() = {
 return([
  [-257013, 6038226, -3628881, 540351],
  [69, -1636, 1320, -232],
  [542, -12826, 9789, -1680],
  [-350, 8311, -6983, 1292],
  [66, -1565, 1265, -231],
  [-6988, 166160, -144698, 27453],
  [784, -18592, 15088, -2768],
  [-9, 427/2, -699/4, 131/4],
  [-60, 1423, -1157, 217],
  [-142, 3373, -2859, 547],
  [-681, 16158, -13294, 2512],
  [-837, 19871, -16605, 3104],
  [-1580, 37353, -27700, 4842],
  [21725, -514600, 403850, -70775],
  [-107000, 2539198, -2098977, 391060],
  [-9615, 227511, -173342, 28800],
  [-9, 213, -163, 113/4],
  [-489, 11613, -9792, 1915],
  [-572, 13582, -11401, 2212],
  [59, -1399, 1131, -201],
  [0, 8, 0, -8],
  [9, -28, -9, 16],
  [-79, 370, 43, -220],
  [-274, 486, 165, -288],
  [-9, 5/2, 31, -15/2],
  [0, 0, -1, 2],
  [-80355, 942042, -1266340, 293468],
  [-40, 468, -1251/2, 142],
  [-8813, 103402, -139838, 33264],
  [95, -1104, 1388, -248],
  [-15/2, 90, -144, 40],
  [-2608269, 30617754, -41558174, 10016056],
  [-51, 597, -794, 176],
  [330, -3875, 5287, -1311],
  [-21/2, 124, -167, 37],
  [56510, -663111, 897600, -214035],
  [-21, 248, -351, 87],
  [78, -913, 1216, -293],
  [-448, 5260, -7152, 1752],
  [-1/2, 6, -19/2, 2],
  [-1375, 16125, -21975, 5350],
  [150, -1763, 2419, -580],
  [32, -499, 438, -86],
  [-216, 3700, -2352, 364],
  [45, -1401/2, 597, -110],
  [-17, 264, -349, 84],
  [913, -9246, 5599, -822],
  [-263, 6522, -4265, 682],
  [-9, 143, -162, 35],
  [-32, 501, -470, 94],
  [-84, 1312, -1180, 222],
  [-140, 2190, -2018, 791/2],
  [-7, 114, -171, 52],
  [54, -829, 534, -85],
  [66, -1031, 930, -184],
  [1098, -16877, 10642, -1633],
  [9, -141, 129, -30],
  [-1, 16, -18, -32],
  [5244430, -40639109, 63219906, -20829491],
  [1, -10, 27, -7],
  [-17, 114, -89, 13],
  [-140, 955, -640, 105],
  [4, -29, 32, 0],
  [-2, 12, -5, 5],
  [644, -4896, 7030, -1937],
  [-2052, 15645, -22819, 5638],
  [1/4, -3/4, -17/4, 3/2],
  [-8, 59, -76, 12],
  [-4314708, 33435583, -52018999, 17145104],
  [-11910, 93009, -148819, 53626],
  [-5703, 33671, -21597, 3404],
  [11, -77, 84, -23],
  [-10, 76, -107, 19],
  [3, -25, 45, -8],
  [1, -19/2, 91/4, -37/4],
  [-256, 1534, -245, -516],
  [-1, 7, -3, -8],
  [11, -83, 117, -26],
  [0, -99, -110, 110, 44],
  [1054, 1779, -957, -863, -143],
  [-5, -8, 12, 16, -3],
  [8, 7, -17, -15, -7],
  [-4, -5, 15, 10, -6],
  [1283, 2563, -2823, -5898, -1282],
  [1024, 1792, -3840, -5632, 1792],
  [3, 6, -6, -15, -7],
  [1/2, 1/2, -3/2, 1/4, 5/4],
  [122815, 341583, 79860, -278058, -78529],
  [9405, 24717, 4103, -19327, -5445],
  [-22, -97, -7, 578, 199],
  [128, 192, -512, -128, 448],
  [37, 49, -69, -166, -70],
  [45, 45, -113, -146, -18],
  [-23, -31, 124, 56, -125],
  [0, 3, -4, -11, 10],
  [37, 32, -91, -99, -12],
  [-24/11, -28/11, 62/11, 75/11, -10/11],
  [3, 8, -5, -26, -2],
  [-19/11, 9/11, 39/11, -63/11, 70/11],
  [-140/11, -178/11, 655/11, 190/11, -425/11],
  [-45064/11, -45058/11, 123943/11, 78862/11, -11293/11],
  [-11266/11, 22533/11, 67591/11, -33794/11, -22527/11],
  [1, 5/4, -17/4, -7/4, 13/4],
  [25/11, 42/11, -93/11, -140/11, 103/11],
  [20/11, -28/11, -59/11, 141/11, 78/11],
  [693, 5269, 5115, -5918, -1969],
  [-389, -1387, -646, 1261, 387],
  [11, -1, -30, 18, 3],
  [-48, -48, 64, 64, 192],
  [1, 12, -4, -24, 6],
  [12, -1, -39, 22, 16],
  [-249, -193, 557, 210, 258],
  [-22, -27, 55, 82, 25],
  [-4, 2, 17, 4, -6],
  [-8, -9, 41, 41, -52, -27],
  [21, 0, -77, 23, 36, 1],
  [-9, -13, 38, 48, -30, -22],
  [-13/4, -7/4, 13, 12, -12, -63/4],
  [-5, -19/4, 41/2, 79/4, -37/2, -59/4],
  [8, -3, -11, 23, -60, -2],
  [1, 5, -2, -20, -4, 16],
  [-3, -7, 9, 29, -3, -16],
  [4, 9, -14, -30, -1, 12],
  [-2, 0, 9, -3, -14, 9],
  [-38, -4, 128, -40, -80, 17],
  [10, -8, -53, 24, 35, 1],
  [-13, -27, 47, 94, -22, -12],
  [-16, 41/4, 249/4, -39, -73/2, 27/2],
  [-15, 9, 239/4, -133/4, -153/4, 41/4],
  [12, 0, -48, 24, 24, -32],
  [5, 4, -15, -15, -5, 12],
  [-6, 4, 26, -3, -25, -9],
  [-14, -13, 58, 61, -51, -46],
  [-12, -4, 51, 20, -52, -18],
  [401/13, 150/13, -1250/13, 212/13, 581/13, -183/13],
  [-1, 0, 2, 2, 5, 0],
  [-8, -4, 32, 4, -24, 8],
  [-1, -1, 3, 17/4, 1, -4],
  [-48/13, -1/13, 173/13, 5/13, -18/13, -63/13],
  [-12, -4, 60, -16, -92, 48],
  [-28/13, -19/13, 63/13, 108/13, 61/13, -183/13],
  [-5, -3, 25, 6, -32, 3],
  [-256/13, -209/13, 875/13, 577/13, -304/13, -310/13],
  [-61/13, -118/13, 238/13, 395/13, -83/13, -89/13],
  [-2, -3, 12, 4, -11, 9],
  [6, 6, -26, -23, 26, 15],
  [0, -3, -7, 7, 24, 3],
  [5, 7, -23, -19, 23, 3],
  [-2, -7, -11, 38, 71, -35],
  [-15, -33, 57, 122, -14, -44],
  [17, 23, -79, -58, 82, 12],
  [-2, -1, 14, 4, -17, -9]
 ])
}
localbasis(r,t,l) = {
  my(L=matrix(2*l,0),X,F,v,w);
  for(j=1,l,
    pos++; w=inputs[pos];
    check(#w==g,"wrong field degree");
    X=Mod(Pol(w,y),K.pol);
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
  if(n!=16,
    check(abs(norm(ts[2]))==1 && vecsum(bits(ts[2]))==0,"twist unit");
    check(#nfroots(K,x^2-ts[2])==0,"trivial twist"));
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
    bound(T*(a-b),T*(a-d),expected))
}

eleven()={
  my(P=y^5+y^4-4*y^3-3*y^2+3*y+1,u=Mod(y,P),S,R,T,a,b,d,det0,k);
  g=5;K=bnfinit(P); S=concat([-1],K.fu);
  check(bnfcertify(K) && K.no==1 && K.index==1 && K.disc==14641,"quintic field");
  check(matrank(matconcat(vector(5,i,bits(S[i])))*Mod(1,2))==5,"unit signatures");
  check(#idealprimedec(K,11)==1 && idealprimedec(K,11)[1][3]==5,"ramification");
  for(n=1,2,
    R=vector(5,i,1/(2+(-1)^(n+1)*polchebyshev(i,1,u/2)*2));
    for(j=0,1,
      k=if(n==2 && j==0,4,3);
      a=R[1];b=R[2];d=R[k];T=11^j;
      det0=T^3*(b-a)*(d-a)*(b-d);
      prs=Vec(idealfactor(K,det0)[,1]);
      if(!sum(i=1,#prs,prs[i][1]==2),prs=concat(prs,idealprimedec(K,2)));
      D=concat(S,apply(w->nfbasistoalg(K,bnfisprincipal(K,w)[2]),prs));
      print1("L=",n*11," k=",k," T=",T);
      bound(T*(a-b),T*(a-d),if(n==1 && j==0,2,1))));
  print("All four quintic descent bounds verified.")
}

thirteen()={
  my(P=y^6+y^5-5*y^4-4*y^3+6*y^2+3*y-1,u=Mod(y,P),S,R,T,a,b,d,det0,k);
  g=6;K=bnfinit(P); S=concat([-1],K.fu);
  check(bnfcertify(K) && K.no==1 && K.index==1 && K.disc==371293,"sextic field");
  check(matrank(matconcat(vector(g,i,bits(S[i])))*Mod(1,2))==g,"unit signatures");
  check(norm(2-u)==13 && #idealprimedec(K,13)==1 && idealprimedec(K,13)[1][3]==6,"ramification");
  for(n=1,2,
    R=vector(g,i,1/(2+(-1)^(n+1)*polchebyshev(i,1,u/2)*2));
    for(j=0,1,
      k=if(n==1 && j==1,4,3);
      a=R[1];b=R[2];d=R[k];T=(2-u)^j;
      det0=T^3*(b-a)*(d-a)*(b-d);
      prs=if(abs(norm(det0))==1,[],Vec(idealfactor(K,det0)[,1]));
      if(!sum(i=1,#prs,prs[i][1]==2),prs=concat(prs,idealprimedec(K,2)));
      D=concat(S,apply(w->nfbasistoalg(K,bnfisprincipal(K,w)[2]),prs));
      print1("L=",n*13," k=",k," twist=",j);
      bound(T*(a-b),T*(a-d),1)));
  print("All four sextic descent bounds verified.")
}

allrows() = {
  my(P,u);
  P=y^4-24*y^3+26*y^2-9*y+1;u=Mod(y,P);
  run(15,P,[u,337-1742*u+2089*u^2-88*u^3,20-148*u+281*u^2-12*u^3,-333+1889*u-2370*u^2+100*u^3],[1,u/(4*u-1)],1);
  P=y^4-4*y^2+2;u=Mod(y,P);
  run(16,P,[u^2+u^3/2,u^2-u^3/2,4-5*u-u^2+3*u^3/2,4+5*u-u^2-3*u^3/2],[1],2);
  P=y^4-12*y^3+19*y^2-8*y+1;u=Mod(y,P);
  run(20,P,[u,64-257*u+188*u^2-16*u^3,8-35*u+34*u^2-3*u^3,-60+291*u-222*u^2+19*u^3],[1,u],1);
  P=y^4-16*y^3+20*y^2-8*y+1;u=Mod(y,P);
  run(24,P,[u,64-257*u+252*u^2-16*u^3,14-88*u+138*u^2-9*u^3,-62+344*u-390*u^2+25*u^3],[1,u],1);
  P=y^4-8*y^3+14*y^2-7*y+1;u=Mod(y,P);
  run(30,P,[u,-1+6*u-u^2,16-48*u+31*u^2-4*u^3,-7+41*u-30*u^2+4*u^3],[1,u],2);
  print("All nine quartic descent bounds verified.");
  eleven();
  thirteen();
  check(pos==#inputs,"unused data");
  print("All ",pos," local abscissas verified.")

}
inputs=samples();
pos=0;
setrand(1216030);
allrows()
