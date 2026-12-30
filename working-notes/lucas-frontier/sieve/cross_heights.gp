\\ PARI/GP 2.17. Finite checks of both local-height calculations.
\\ No division-polynomial recursion from the Python scripts is used.
\\ All p-adic inputs are truncated to explicit precision.
require(b)=if(!b,error("cross_heights failed"));
log5(c)=log(c+O(5^38));
res5(c)=if(padicprec(c,5)<1,error("insufficient precision"),lift(c)%5);
vlog(E,k,P)=if(#P==1,0,my(R=ellmul(E,P,k));if(#R==1,0,ellpadiclog(E,5,18,R)/k));

\\ Evaluate a homogeneous pair, retaining its scale.
hom(U,d,v)=if(v[2]==0,[v[1]^d,0],vector(2,i,v[2]^d*subst(U[i],x,v[1]/v[2])));
local5(i,v)={
  my(k=ord[i], d=k^2, w=hom(Fk[i],d,v), ww, L, L2);
  require(valuation(w[1],5)==0 && valuation(w[2],5)>=2);
  L=-log5(w[1])/(2*d);
  w=vector(2,j,w[j]+O(5^38));
  for(j=1,4,
    ww=vector(2,b,w[1]^25*subst(F5[i][b],x,w[2]/w[1])); d*=25;
    require(valuation(ww[1],5)==0 && valuation(ww[2],5)>=2*j+2);
    L2=-log(ww[1])/(2*d);
    require(padicprec(L2,5)>=2*j && valuation(L2-L,5)>=2*j);
    w=ww;L=L2;
  ); L;
};

\\ Check the local corrections on multiples directly via eight doublings.
localbad(i,p,v)={
  my(w=v,d=0,h,vals=vector(8));
  for(j=1,8,
    w=hom(F2[i],4,w);
    h=min(valuation(w[1],p),valuation(w[2],p));vals[j]=h;
    w=vector(2,b,lift(Mod(w[b]/p^h,p^48)));d+=h/(2*4^j);
    if(j>1,require(h==vals[2]))
  );
  d+vals[2]/(6*4^8);
};
ht(i,v)=local5(i,v)+localbad(i,2,v)*log5(2)+localbad(i,pr,v)*log5(pr);

{
for(ind=1,2,
  pr=if(ind==1,7,3); stride=if(ind==1,25,5);
  curves=if(ind==1,[[0,-1,0,-2,1],[0,14,0,49,49]],[[0,0,0,-3,-1],[0,9,0,18,9]]);
  gens=if(ind==1,[[0,1],[-7,7]],[[-1,1],[-3,3]]);
  Es=vector(2,i,ellinit(curves[i]));ord=vector(2,i,ellcard(Es[i],5));
  Fk=vector(2,i,ellxn(Es[i],ord[i]));F2=vector(2,i,ellxn(Es[i],2));
  F5=vector(2,i,vector(2,j,polrecip(ellxn(Es[i],5)[j])*x^(j-1)));
  logs=vector(2,i,vlog(Es[i],ord[i],gens[i]));
  heights=vector(2,i,ht(i,[gens[i][1],1]));
  vals=[res5(logs[1]/stride),res5(logs[2]/5),res5(heights[1]/5),res5(heights[2]/5)];
  require(vals==if(ind==1,[3,4,4,0],[2,4,2,3]));
  print("Index ",if(ind==1,28,36),": log and height residues ",vals);
  for(i=1,2,
    for(n=1,12,
      c=ellmul(Es[i],gens[i],n)[1];
      h=ht(i,[numerator(c),denominator(c)]);
      require(padicprec(h,5)>=10 && valuation(h-n^2*heights[i],5)>=10)
    )
  );
  print("Checked multiples 1..12 on both curves modulo 5^10");
  vals2=if(ind==1,[-1/4,1/3,0],[1/4,0,-1/3]);
  rows=List();
  for(o=0,2,for(j=0,24,
    if(o,
      t=o+stride*j;
      y=sqrt(t^6-if(ind==1,7,6)*t^4+if(ind==1,14,9)*t^2-pr+O(5^48));
      if(lift(y)%5!=1,y=-y);
      coords=[[t^2-2,1],[-pr,t^2]];
      pts=[[t^2-2,y],[-pr/t^2,pr*y/t^3]],
      z=stride*j;
      y=sqrt(1-if(ind==1,7,6)*z^2+if(ind==1,14,9)*z^4-pr*z^6+O(5^48));
      if(lift(y)%5!=1,y=-y);
      coords=[[1-2*z^2,z^2],[-pr*z^2,1]];
      pts=[if(z,[1/z^2-2,y/z^3],[0]),[-pr*z^2,pr*y]]
    );
    mn=vector(2,i,vlog(Es[i],ord[i],pts[i])/logs[i]);
    ls=vector(2,i,local5(i,coords[i]));
    for(v=1,3,
      u=vals2[v];
      val=(ls[1]-ls[2]+u*log5(2)-log5(pr)/3-mn[1]^2*heights[1]+mn[2]^2*heights[2])/5;
      require(padicprec(val,5)>=8);
      if(j<5 && !res5(val),listput(rows,[o,v,j,res5(mn[1]),res5(mn[2])]));
      if(v==(o+2)%3+1,
        require(valuation(val,5)>=if(j==0,8,0));
        if(j%5==0 && j>0, require(valuation(val,5)==if(o,1,2)))
      )
    )
  ));
  require(#rows==if(ind==1,11,10));
  print("Admissible [center, column, j, m, n] ",Vec(rows));
  print("25 inputs on each disc. Surviving residue roots have the predicted valuations.");
  if(ind==1,rows28=Vec(rows));
)
}

\\ Cross-check the 28 sieve using only necessary x-coordinate relations.
\\ No torsion variables. Positive multiples run modulo 180 and 630.
compat(A,B)=if(#A==1,#B==2&&B[1]==0,if(A[1]==-2,#B==1,#B==2&&issquare(A[1]+2)&&B[1]*(A[1]+2)==-7));
curves=[[0,-1,0,-2,1],[0,14,0,49,49]];
gens=[[0,1],[-7,7]];
mods=[5,3,11,71,127];
MM=[180,630];
{
for(i=1,2,for(d=1,4,
  p=[[13,5,3,17],[13,11,3,5]][i][d];r=[2,3,5,7][d];
  E=ellinit(curves[i],p); G=ellgroup(E,,1)[3];
  H=Set([[0]]);
  for(j=1,#G,
    H=Set(concat(vector(ellorder(E,G[j]),m,vector(#H,k,elladd(E,H[k],ellmul(E,G[j],r*m))))))
  );
  require(#H==prod(j=1,#ellgroup(E),ellgroup(E)[j]/gcd(r,ellgroup(E)[j])));
  require(!setsearch(H,Mod(gens[i],p)));
))
}
print("Eight independent saturation checks at 28 passed");
es=vector(2,i,vector(5,k,ellinit(curves[i],mods[k])));
pts=vector(2,i,vector(5,k,vector(MM[i],j,ellmul(es[i][k],gens[i],j-1))));
require(vector(2,i,lcm(vector(5,k,ellorder(es[i][k],gens[i]))))==MM);
surv=List();
{
for(j=1,#rows28,
  row=rows28[j];
  o=row[1];count=0;
  forstep(m=row[4],MM[1]-1,5,if((m-[0,-3,2][o+1])%9==0,
    forstep(n=row[5],MM[2]-1,5,if((n-[-2,1,4][o+1])%7==0,
      if(prod(k=2,5,compat(pts[1][k][m+1],pts[2][k][n+1])),count++)
    ))
  ));
  if(count,listput(surv,[row[1],row[2],row[3],count]));
)
}
print("Index 28 sieve [center, column, j, lifts] ",Vec(surv));
require(Vec(surv)==[[0,3,0,1],[1,1,0,1],[2,2,0,1]]);
