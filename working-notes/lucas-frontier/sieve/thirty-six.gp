models=[[0,0,0,-3,-1],[0,9,0,18,9],[0,-27,0,162,-243]];
{
for(i=1,3,
 E=ellinit(models[i]);
 R=ellrank(E);T=elltors(E);r=[1,1,0][i];
 print("Model ",i," ",models[i]," rank bounds ",[R[1],R[2]]," torsion ",T);
 if(R[1]!=r || R[2]!=r || T[1]!=[1,3,1][i],error("Incorrect rank or torsion"))
)
}
