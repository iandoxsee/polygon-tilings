\\ Independent class number checks. Run gp -s 512M -fq paired-signs.gp
\\ Ian Doxsee used Astra 6.3 extensively.
checkclass(D,e,h)={
  my(f=if(D==91,galoissubcyclo(D,[2,D-1]),polsubcyclo(D,e)));
  if(poldegree(f)!=e,error("degree"));
  my(B=bnfinit(f,1));
  if(B.no!=h || bnfcertify(B)!=1,error("class number"));
  print(D," degree ",e," certified class number ",B.no,"  ",B.cyc);
}
checkclass(91,3,3)
checkclass(277,3,4)
checkclass(3301,5,16)
checkclass(29,7,1)
checkclass(491,7,8)
checkclass(953,7,71)
checkclass(163,3,4)
checkclass(163,9,4)
