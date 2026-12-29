models=[[0,-4,0,2,0],[0,8,0,4,0],[0,0,0,4,0]];
{
for (i=1,#models,
  E=ellinit(models[i]);
  R=ellrank(E);
  T=elltors(E);
  print("E",i,": rank ",R,", torsion ",T);
  if (R[2]!=0 || T[1]!=[2,4,4][i],error("Unexpected rank or torsion"))
);
}
