"""Generate the vector figures and typeset the note locally."""
from io import BytesIO
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from two_bits import first_hit
from cover import count
from itertools import combinations

INK="#182631"
GREY="#526575"
FAINT="#CEDADE"
MAIN="#056B6B"
ACCENT="#A74222"
PLAIN="#E5F2EE"
WIDTH=465


def label(pdf,x,y,t,font="Helvetica",size=10,color=INK,anchor="left"):
    pdf.setFillColor(HexColor(color))
    pdf.setFont(font,size)
    draw={"left":pdf.drawString,"right":pdf.drawRightString,"center":pdf.drawCentredString}
    draw[anchor](x,y,str(t))


def line(pdf,x0,y0,x1,y1,w=.75,col=FAINT):
    pdf.setStrokeColor(HexColor(col))
    pdf.setLineWidth(w)
    pdf.line(x0,y0,x1,y1)


def intro(folder):
    p = Canvas(str(folder/"intro.pdf"), pagesize=(WIDTH,85), invariant=True)
    x = int("bda12e38e38d5555555555550", 16)
    assert first_hit(x,110)==110 and first_hit(x+2,1600)==1506
    for j,num in enumerate((None,x,x+2)):
        bits=f"{num:0100b}" if num else "1?11"+"?"*96
        y=64-24*j
        label(p,0,y,("You set","One answer","Add 2")[j],"Helvetica",10,GREY)
        for k in [0,1,2,3,4,5,96,97,98,99]:
            col=MAIN if k in (2,3) else (ACCENT if j and k==98 else INK)
            left=76+k*19 if k<6 else 276+(k-96)*19
            p.setFillColor(HexColor(PLAIN if col==MAIN else '#F9ECE5' if col==ACCENT else '#F2F4F4'))
            p.rect(left,y-5,17,20,fill=1,stroke=0)
            label(p,left+8.5,y,bits[k],'Courier-Bold',13,col,'center')
        label(p,232,y,'90 free bits' if not j else 'same 90 bits','Helvetica',9.5,GREY,'center')
        label(p,WIDTH-3,y,('','110 steps','1,506 steps')[j],'Helvetica-Bold',11,MAIN if j==1 else INK,'right')
    p.save()


def flips(folder):
    rows=(ROOT/"flips.txt").read_text(encoding="utf8").splitlines()
    assert len(rows)==42
    p=Canvas(str(folder/"flips.pdf"),pagesize=(WIDTH,232),invariant=True)
    for side in range(2):
        l=242*side
        label(p,l,218,'x in hexadecimal','Helvetica-Bold',9,INK)
        for j,t in enumerate(['Add','Short','Long']):
            label(p,l+158+31*j,218,t,'Helvetica-Bold',8,INK,'right')
        line(p,l,213,l+220,213)
        for i,row in enumerate(rows[21*side:21*(side+1)]):
            h,k,t,u=row.split()
            x=int(h,16)
            d=1<<int(k)
            assert x&d==0 and int(t)==first_hit(x,110)
            assert first_hit(x+d,int(u))==int(u)>=1289
            y=202-i*9.6
            label(p,l,y,h.upper(),"Courier",8.5,INK)
            for j,v in enumerate([d,t,u]):
                label(p,l+158+31*j,y,v,'Helvetica',8.4,[GREY,MAIN,ACCENT][j],'right')
    p.save()


def pair(folder):
    p=Canvas(str(folder/"pair.pdf"),pagesize=(WIDTH,161),invariant=True)
    def X(t):return 24+(WIDTH-44)*t/1824
    def Y(z):return 22+0.77*z
    for k in [0,50,100,150]:
        line(p,23,Y(k),WIDTH-18,Y(k),.6)
        label(p,18,Y(k)-3,k,"Helvetica",9,GREY,"right")
    for i in [0,400,800,1200,1600,1824]:
        label(p,X(i),8,str(i),"Helvetica",9,GREY,"center")
    label(p,22,150,"Current bit length","Helvetica",9,GREY)
    label(p,WIDTH-18,150,"Ordinary step","Helvetica",9,GREY,"right")
    for x,color,t in [(1001577310638699256682837792081,MAIN,1824),
                      (1001577310638699256682837792080,ACCENT,110)]:
        assert first_hit(x,2000)==t
        path=p.beginPath()
        path.moveTo(X(0),Y(x.bit_length()))
        for i in range(t):
            x=3*x+1 if x&1 else x//2
            path.lineTo(X(i+1),Y(x.bit_length()))
        p.setStrokeColor(HexColor(color))
        p.setLineWidth(1 if t>110 else 1.65)
        p.setLineJoin(1)
        p.drawPath(path)
        p.setFillColor(HexColor(color))
        p.circle(X(t),Y(1),2.3,stroke=0,fill=1)
    label(p,X(135),Y(18),"x reaches 1 at step 110","Helvetica-Bold",9.8,ACCENT)
    label(p,WIDTH-18,Y(119),"x + 1 reaches 1 at step 1,824","Helvetica-Bold",9.8,MAIN,"right")
    p.save()


def deck(folder):
    short=(ROOT/"starts.txt").read_text(encoding="utf8").split()
    long=(ROOT/"climbs.txt").read_text(encoding="utf8").splitlines()
    p=Canvas(str(folder/"deck.pdf"),pagesize=(WIDTH,228),invariant=True)
    for side,rows in enumerate((short,long)):
        shift=side*243
        xs=[int(s.split()[0],16) for s in rows]
        assert len(set(xs))==len(xs)==22-side and all(x.bit_length()==100 for x in xs)
        assert all(len({(x>>i&1,x>>j&1) for x in xs})==4 for i,j in combinations(range(99),2))
        label(p,shift,215,"Long paths" if side else "Short paths","Helvetica-Bold",9,MAIN if side else ACCENT)
        label(p,shift+218,215,"Steps","Helvetica-Bold",9,INK,"right")
        line(p,shift,211,shift+218,211)
        for i,x in enumerate(xs):
            y=201-i*9.18
            t = first_hit(x,2500)
            if side:
                assert t==int(rows[i].split()[1]) and t>2000
                z=x
                for _ in range(int(rows[i].split()[2])):
                    z = 3*z+1 if z%2 else z//2
                assert z > 2**154
            else:
                assert t<=110
            s=f"{x:025X}"
            text=" ".join(s[j:j+5] for j in range(0,25,5))
            label(p,shift,y,text,"Courier",9.55,INK)
            label(p,shift+218,y,t,"Helvetica",8.6,GREY,"right")
    assert count(100,10,{})==93640
    p.save()


def build():
    tmp=ROOT/"tmp"/"pdfs"
    tmp.mkdir(parents=True,exist_ok=True)
    folder=ROOT/"output"/"pdf"
    folder.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=tmp) as td:
        work = Path(td)
        for fig in [intro,pair,deck,flips]:
            fig(work)
        shutil.copyfile(ROOT/"paper"/"fast-bits.tex",work/"fast-bits.tex")
        cmd=["tectonic","--keep-logs","fast-bits.tex"]
        if "--offline" in sys.argv:
            cmd.insert(1,"--only-cached")
        subprocess.run(cmd,cwd=work,check=True)
        warnings=[line for line in (work/"fast-bits.log").read_text(encoding="utf8").splitlines()
                  if any(x in line for x in ["Overfull", "Missing character", "LaTeX Warning"])]
        if warnings:
            print(warnings[:12])
        source=PdfReader(work/"fast-bits.pdf")
        out=PdfWriter()
        for i,page in enumerate(source.pages):
            w,h=map(float,(page.mediabox.width,page.mediabox.height))
            buf=BytesIO()
            p=Canvas(buf,pagesize=(w,h),invariant=True)
            line(p,58,h-43,w-58,h-43)
            label(p,58,h-33,"PRESCRIBED DIGITS", "Helvetica-Bold",9,MAIN)
            label(p,w-58,h-33,"COLLATZ     /     20 DEC 2026", "Helvetica",8.5,GREY,"right")
            line(p,58,43,w-58,43)
            label(p,58,26,"Fast Collatz paths with prescribed bits","Helvetica",9,GREY)
            label(p,w-58,26,f"{i+1}   /   {len(source.pages)}","Helvetica",9,GREY,"right")
            p.showPage()
            p.save()
            page=out.add_page(page)
            page.merge_page(PdfReader(buf).pages[0])
            print("Page",i+1)
        out.add_metadata({"/Title":"Fast Collatz paths with prescribed bits", "/Author":"Rahil Banthia",
                          "/Subject":"Binary covering arrays under a time constraint"})
        out.write(str(folder/"fast-bits.pdf"))


if __name__=="__main__":
    build()
