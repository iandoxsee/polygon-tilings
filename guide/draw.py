"""Illustrate two worked examples from the walkthrough. Uses the six-layout catalogue."""
from pathlib import Path
from math import sqrt, sin, cos, pi
import json

HERE = Path(__file__).resolve().parent
INK = "#193752"
COLORS = ["#83d4c2", "#ffd18a", "#b8cdf9", "#f3a5a0", "#cfb6e9"]

def save(name, title, height, items):
    body = "\n".join(items)
    (HERE / name).write_text(f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 {height}"
 font-family="DejaVu Sans,sans-serif" font-weight="bold" text-anchor="middle" fill="{INK}">
<title>{title}</title>
<rect width="900" height="{height}" rx="14" fill="#f7fafc"/>
{body}
</svg>
''')

def text(x, y, label, size=16):
    return f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}">{label}</text>'

def pillows():
    items = []
    for i, word in enumerate(["HH","HVV","VHV","VVH","VVVV"]):
        x = 18 + i*180
        start = x
        for block in word:
            w,h = (36,72) if block=="V" else (72,36)
            for y in range(20,92,h):
                fill = COLORS[int(block=="V")]
                items.append(f'<rect x="{x+1}" y="{y+1}" width="{w-2}" height="{h-2}" rx="5" fill="{fill}" stroke="{INK}" stroke-width="2"/>')
            x += w
        assert x-start == 144
        items.append(text(start+72,119,f'{word.count("V")} vertical'))
    save("pillows.svg","Five domino tilings of a two by four rectangle",140,items)

def hexagons():
    boards = json.loads((HERE.parent/"hexagons/six-layouts.json").read_text())
    items = []
    for col, n in enumerate([1,15,17]):
        board = boards[n-1]
        cx = 150+300*col
        scale = 129/board["side"]
        for poly,label in zip(board["polygons"],board["shapes"]):
            points = [(cx+scale*(x+y/2),136-scale*y*sqrt(3)/2) for x,y in poly]
            coords = " ".join(f"{x:.3f},{y:.3f}" for x,y in points)
            fill = COLORS[ord(label)-65]
            items.append(f'<polygon points="{coords}" fill="{fill}" stroke="{INK}" stroke-width="2" stroke-linejoin="round"/>')
            x,y = [sum(t)/len(t) for t in zip(*points)]
            items.append(text(x,y+5,label))
        count = len(set(board["shapes"]))
        items.append(text(cx,284,f'{count} shape' + ('s' if count>1 else '')))
    save("hexagons.svg","Six equal areas with one, three and five distinct shapes",306,items)



def poly(points, color, border=INK, width=2):
    coords = " ".join(f"{x:.2f},{y:.2f}" for x,y in points)
    return f'<polygon points="{coords}" fill="{color}" stroke="{border}" stroke-width="{width}" stroke-linejoin="round"/>'

def line(a,b,color=INK,width=2):
    return f'<path d="M{a[0]:.2f},{a[1]:.2f} L{b[0]:.2f},{b[1]:.2f}" stroke="{color}" stroke-width="{width}"/>'

def circle(p,r,color,border=INK):
    return f'<circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}" stroke="{border}" stroke-width="2"/>'

def polar(p,r,angle):
    return p[0]+r*cos(angle),p[1]+r*sin(angle)

def box(x,y,w,h,fill):
    return poly([(x,y),(x+w,y),(x+w,y+h),(x,y+h)],fill)

def mean(points):
    return tuple(sum(col)/len(points) for col in zip(*points))

def triangles():
    items=[]
    for col,title in enumerate(["4 small triangles","4 × 2 = 8 pieces","4 × 6 = 24 pieces"]):
        x = 150+300*col
        a,b,c = (x,18),(x-120,18+120*sqrt(3)),(x+120,18+120*sqrt(3))
        p,q,r = mean([a,b]),mean([b,c]),mean([a,c])
        for k,tri in enumerate([(a,p,r),(p,b,q),(q,c,r),(q,r,p)]):
            mid = [mean([tri[j-1],tri[j]]) for j in range(3)]
            if col==0:
                items.append(poly(tri,COLORS[k]))
            elif col==1:
                for j in (1,2):
                    items.append(poly([tri[0],tri[j],mid[2]],COLORS[j-1]))
            else:
                for j in range(3):
                    for t in (0,1):
                        items.append(poly([tri[j-t],mid[j],mean(tri)],COLORS[t],width=1.6))
        items.append(text(x,266,title,20))
    save("counts.svg","Two ways to subdivide four triangles",290,items)

def dominoes():
    items = []
    for col,n in enumerate((1,2)):
        x=50+450*col
        for i in range(7):
            for j in range(2):
                items.append(box(x+50*i,30+50*j,50,50,"#e4ecf5"))
        if n==1:
            items.append(box(x,30,50,100,COLORS[1]))
        else:
            for j in range(2):
                items.append(box(x,30+50*j,100,50,COLORS[0]))
        items.append(text(x+175,172,f"{7-n} columns left",21))
    save("dominoes.svg","Use one vertical domino or two horizontal ones",200,items)

def seams():
    items=[]
    for j,steps in enumerate([[7,7,7],[5,8,8]]):
        x=72
        for i,n in enumerate(steps):
            y=92+58*(j-1)
            items.extend([box(x,y,n*36,58,COLORS[(i+2*j)%4]),text(x+n*18,y+37,n,23)])
            x+=36*n
    for n in (5,7,13,14):
        x=72+36*n
        items.append(circle((x,92),6,"#bc393e","#ffffff"))
    items.append(text(450,192,"21 units on each side   ·   4 split contacts",21))
    save("contacts.svg","Four mismatched breaks on a seam of length 21",218,items)

def edges():
    red,blue = "#c43d54","#336cc0"
    p=[]
    for i,caption in enumerate(("Unit edge","One bend","Matched edges")):
        x=150+300*i
        a,b,c=(x-108,115),(x,72 if i else 115),(x+108,115)
        if i==2:
            p.extend([poly([a,b,c,(x+72,24),(x-72,24)],COLORS[0]),
                      poly([a,b,c,(x+73,166),(x-73,166)],COLORS[1])])
        p.extend([line(a,b,width=5),line(b,c,width=5),circle(a,10,red),circle(c,10,blue),
                  text(x,209,caption,21)])
    save("edge.svg","Replace a unit edge with a common bent path",234,p)
    p=[]
    for k in range(3):
        x=151+k*299
        # A convex and a reflex sector meet at their shared bend.
        a,b,c=(x-100,118),(x,58),(x+100,118)
        if k in (0,2):
            p.append(poly([a,b,c,(x+65,166),(x-65,166)],COLORS[1]))
        if k in (1,2):
            p.append(poly([a,b,c,(x+85,20),(x-85,20)],COLORS[0]))
        p.extend([circle(b,6,INK),text(x,207,["Convex","Concave","Full turn"][k],22)])
    save("bends.svg","One convex and one concave bend leave no gap",232,p)

def rings():
    p=[]
    angle=5*pi/7
    center=(198,168)
    for m in (0,1):
        a=pi-m*angle
        pts=[center]+[polar(center,128,a-angle*j/60) for j in range(61)]
        p.append(poly(pts,COLORS[m]))
        p.append(text(*polar(center,80,a-angle/2), "128.6°",18))
    p.append(poly([center]+[polar(center,128,pi-angle*2-(2*pi-2*angle)*j/60) for j in range(61)],"#ffffff"))
    p.append(text(*polar(center,83,-pi+pi/3.5),"102.9°",18))
    p.extend([text(612,117,"Two corners use 257.1°",25),text(612,165,"Only 102.9° remains",25),
              text(612,214,"A third corner needs 128.6°",21)])
    save("corona.svg","A regular heptagon leaves a gap",328,p)
    p=[]
    for col,(labels,title) in enumerate([("AAABCDE","One triple"),("AABBCDE","Two pairs")]):
        x=225+450*col
        pts=[polar((x,141),105,-pi/2+i*2*pi/7) for i in range(7)]
        for j,label in enumerate(labels):
            a,b=pts[j-1],pts[j]
            color=["#087968","#b35b00","#365caf","#a23346","#7a489f"][ord(label)-65]
            p.append(line(a,b,color,8))
            u,v=mean([a,b])
            p.append(text(x+1.27*(u-x),148+1.27*(v-141),label,22))
        p.append(text(x,148,title,20))
    p.append(text(450,308,"Edge labels only   ·   lengths not to scale",18))
    save("patterns.svg","Ways seven sides can have five distinct length labels",332,p)

def subsets():
    p=[]
    for i,present in enumerate(((1,2,3,4),(1,3,4,5,6))):
        y=30+i*112
        p.append(text(98,y+54,"Strip "+("A" if not i else "B"),23))
        for j in range(1,7):
            u=151+j*103
            s=14*j
            p.append(box(u-s/2,y+87-s,s,s,COLORS[0] if j in (1,3,4) else COLORS[1])
                     if j in present else text(u,y+66,"–",20))
            p.append(text(u,y+108,j,18))
    p.append(text(450,300,"Both size sets require 1, 3 and 4",22))
    save("squares.svg","The two surviving size sets overlap",328,p)

def covers(cells, tiles):
    def rec(todo):
        if not todo:
            yield []
            return
        x = min(todo)
        for tile in tiles:
            if x in tile and todo.issuperset(tile):
                for rest in rec(todo.difference(tile)):
                    yield [tile]+rest
    return list(rec(cells))

def stones():
    n = 9
    dots = {(x,y) for x in range(n) for y in range(n-x)}
    shapes = [((x,y),(x+1,y),third) for x,y in sorted(dots)
              for third in ((x+1,y-1),(x,y+1))]
    pairs=covers(dots,shapes)
    assert len(pairs)==2
    items=[]
    for col,cover in enumerate(pairs):
        def point(x,y):
            return (225+450*col+21*(x-y),27+21*sqrt(3)*(x+y))
        for stone in cover:
            color = COLORS[1 if (1,1) in stone else 0]
            pts = [point(x,y) for x,y in stone]
            items.append(poly(pts,color))
            for p in pts:
                items.append(circle(p,4.8,INK))
        items.append(text(225+450*col,364,
                          "Third row paired "+("left" if (0,2) in next(t for t in cover if (1,1) in t) else "right"),22))
    save("stones.svg","Both tilings of a nine-row triangular board",393,items)

def benzels():
    def rotate(t):
        return tuple(p[1:]+p[:1] for p in t)
    side=18
    cells={(x,y,1-x-y) for x in range(-7,8) for y in range(-7,8) for z in [1-x-y]
           if min(y-x,z-y,x-z)>=-4 and max(y-x,z-y,x-z)<=6}
    bones=[]
    for x,y,z in sorted(cells):
        t=tuple((x+i,y-i,z) for i in (-1,0,1))
        bones.extend([t,rotate(t),rotate(rotate(t))])
    solutions=covers(cells,bones)
    assert len(solutions)==2 and len(cells)==27
    items=[]
    for col,solution in enumerate(solutions):
        def point(x,y,z):
            return (225+450*col+side*sqrt(3)*(x+y/2-0.5),151+side*1.5*(y-1/3))
        for tile in solution:
            assert rotate(tile) in solution
            shade=next(i for i,u in enumerate(zip(*tile)) if len(set(u))==1)
            for a in tile:
                items.append(poly([polar(point(*a),side,pi/6+k*pi/3) for k in range(6)],COLORS[shade],"#ffffff",1.5))
            items.append(line(point(*tile[0]),point(*tile[-1]),width=4))
        items.append(text(225+450*col,315,"Rotation-fixed tiling "+str(col+1),22))
    save("benzels.svg","Two order-two benzels. Each line joins three cells of one tile.",340,items)

if __name__ == "__main__":
    pillows()
    hexagons()
    triangles()
    dominoes()
    seams()
    edges()
    rings()
    subsets()
    stones()
    benzels()
