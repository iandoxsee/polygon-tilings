\\ PARI/GP 2.17.2. Arithmetic and formal group checks in extension.md.
check(ok,label)=if(!ok,error(label));
{
my(E=ellinit([0,8,0,4,0]),R=ellrank(E),T=elltors(E));
check(R[2]==0 && T[1]==4 && ellorder(E,[-2,4])==4,"rational curve");
print("index 48, minus twice a square: ",R," ",T);
}
{
my(w=Mod(x,x^2-x-1),E=ellinit([0,4,0,w^2,0]),G=[-1,w-1],P=ellmul(E,G,3));
check(ellisoncurve(E,G) && valuation(lift(P[1]),3)==-2 && Mod(lift(-P[1]/P[2]/3),3)==1,"direction");
print("index 40 twist: ",P," lambda=1");
my(Z=Set(vector(16,i,Mod((i%4+(i\4)*w)^2,4))),ok=List());
for(i=1,4,my(e=[1,-1,w,-w][i]);if(sum(j=1,#Z,sum(k=1,#Z,if(Z[j]!=0||Z[k]!=0,setsearch(Z,Mod(e*Z[j]^2+4*Z[j]*Z[k]+w^2/e*Z[k]^2,4)),0))),listput(ok,e)));
check(Vec(ok)==[1,-1],"first descent");
print("first descent candidates modulo four: ",ok);
}
print("index 32 exploratory search: ",hyperellratpoints(-x^8+8*x^6-20*x^4+16*x^2-2,5000));
