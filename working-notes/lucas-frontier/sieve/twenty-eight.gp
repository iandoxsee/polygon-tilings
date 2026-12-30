\\ Index 28. Inputs to the height calculation and independent log checks.
models=[[0,-1,0,-2,1],[0,14,0,49,49],[0,7,0,-98,-343]];
G=[[0,1],[-7,7]];
{
for(i=1,3,
 E=ellinit(models[i]);
 R=ellrank(E); T=elltors(E); r=[1,1,0][i];
 print("Model ",models[i]," discriminant ",E.disc," rank bounds ",[R[1],R[2]]," torsion ",T);
 if(R[1]!=r || R[2]!=r || T[1]!=[1,1,3][i],error("rank or torsion"));
 if(i==3,
  if(T[3][1][1]!=14,error("twist")),
  k=ellcard(E,5);
  P=ellmul(E,G[i],k);
  l=ellpadiclog(E,5,5,P)/(k*5^(3-i));
  if(lift(l+O(5))!=[3,4][i],error("formal log"));
  print("log divided by ",5^(3-i)," = ",l)
 )
)
}
