check(p)={
my(T=polsubcyclo(p,6),b=bnfinit(T,1),a=b.fu,z=0,rows=List());
if(bnfcertify(b)!=1,error("certify"));
print(p," ",T," class ",b.cyc);
for(i=1,#b.cyc,
 if(b.cyc[i]!=2,error("order"));
 my(w=bnfisprincipal(b,idealpow(b,b.gen[i],2),3)[2]);
 a=concat(a,nfbasistoalg(b,w)));
for(j=1,140,
 my(l=1+p*j);
 if(!isprime(l),next);
 my(M=matrix(6,#a),pr=idealprimedec(b,l));
 for(i=1,6,
 my(k=nfmodprinit(b,pr[i]));
 for(t=1,#a,my(x=nfmodpr(b,a[t],k));if(x==0,error("zero"));M[i,t]=(x^((l-1)/2)!=1)));
 for(i=2,6,listput(rows,M[i,]-M[1,]));
 z=matrank(Mod(Mat(Vec(rows)~),2));print(l," ",z);if(z==#a,break));
if(z!=#a,error("rank"));
}
check(277)
check(349)
