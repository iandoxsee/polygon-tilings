import json,sys
for line in open('networks.jsonl'):
    g,ex,inn=json.loads(line)
    a=[len(g),len(ex),*sum(g,[])]
    for p in ex+inn:
        a.extend([len(p),*(6*i+d for i,d in p)])
    print(*a)
