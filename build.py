"""Build the article and figures, preserving live text and external links."""
from pathlib import Path
import re, os, sys, math, html, csv, json
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.enums import TA_JUSTIFY, TA_LEFT
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties
from functools import cache
import fitz
ROOT=Path(__file__).resolve().parent
TMP=ROOT/"tmp"/"pdfs"
OUT=ROOT/"output"/"pdf"
FIG=ROOT/"figures"
for path in [TMP,OUT,FIG]: path.mkdir(parents=True,exist_ok=True)
PDF=OUT/"What-a-Concept-Leaves-Out.pdf"
FONTS=Path(os.getenv("FONT_DIR",str(Path(os.getenv("WINDIR","."))/"Fonts")))
for name,stem in (("Book","constan"),("Sans","calibri")):
    for suf,ext in (("",""),("B","b"),("I","i"),("BI","z")):
        pm.registerFont(TTFont(name+suf,str(FONTS/(stem+ext+".ttf"))))
    pm.registerFontFamily(name,normal=name,bold=name+"B",italic=name+"I",boldItalic=name+"BI")
PW,PH=A4
M=73.3
W=PW-2*M
BLACK="#141619"
MUTE="#454a50"
LIGHT="#acb2b6"
ACC="#0d555c"
GREY="#d8dddf"
C=HexColor
def txt(c,x,y,s,font="Sans",size=10,align="left",color=BLACK):
    c.setFillColor(C(color));c.setFont(font,size)
    {"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}[align](x,y,s)
def line(c,x,y,u,v,w=.65,color=BLACK):
    c.setStrokeColor(C(color));c.setLineWidth(w);c.line(x,y,u,v)
def arrow(c,x,y,u,v,color=BLACK):
    line(c,x,y,u,v,.8,color)
    angle=math.atan2(v-y,u-x)
    for z in [-.46,.46]:
        line(c,u,v,u-4*math.cos(angle+z),v-4*math.sin(angle+z),.8,color)
def strong(c,x,y,r=2.3,fill=BLACK,outline=BLACK):
    c.setFillColor(C(fill));c.setStrokeColor(C(outline));c.setLineWidth(.8);c.circle(x,y,r,fill=1,stroke=1)
def drawfig(c,key,x,y):
    c.saveState();c.translate(x,y)
    if key=="perspective":
        xs=[41,157,283,405]
        data=[("Encounter","What happened?"),("Selection","What stood out?"),("Formulation","What was kept?"),("Application","What is needed?")]
        for j,(a,b) in enumerate(data):
            xx=xs[j]
            txt(c,xx,76,a,"BookB",11.4,"center")
            txt(c,xx,44,b,"Sans",9.7,"center",MUTE)
            if j<3: arrow(c,xx+6,62,xs[j+1]-7,62)
            strong(c,xx,62,2.6,BLACK if j!=3 else ACC)
        for a,b,label in [(0,322,"AUTHOR"),(347,W,"READER")]:
            line(c,a,97,b,97,.6,LIGHT)
            txt(c,(a+b)/2,101,label,"SansB",8.6,"center",MUTE)
        p=c.beginPath();p.moveTo(283,37);p.curveTo(283,4,41,4,41,37)
        c.setLineWidth(.85);c.setStrokeColor(C(ACC));c.drawPath(p)
        arrow(c,41,33,41,39,ACC)
        txt(c,162,1,"Revise the expectation after a surprise","SansI",9.3,"center",ACC)
    elif key=="memory":
        xs=[146,225,301,409]
        for xx,a in zip(xs,["Register  A","Retain  R","Retrieve  Q","Recall  Y"]):
            txt(c,xx,95,a,"SansB",10,"center")
        line(c,0,87,W,87,.55,LIGHT);line(c,352,7,352,108,.6,LIGHT)
        for j,(name,row) in enumerate([("Missed instruction","011"),("Lost trace","101"),("Failed retrieval","110")]):
            yy=71-j*27
            txt(c,1,yy-3,name,"Sans",10.3)
            for k,xx in enumerate(xs[:3]):
                if k<2:line(c,xx+8,yy,xs[k+1]-8,yy,.65,LIGHT)
                if row[k]=="1": strong(c,xx,yy,3.6,ACC,ACC)
                else:
                    line(c,xx-3.7,yy-3.7,xx+3.7,yy+3.7,1.3)
                    line(c,xx-3.7,yy+3.7,xx+3.7,yy-3.7,1.3)
            txt(c,xs[-1],yy-3,"Failure","SansB",10,"center")
    elif key=="pairs":
        xs=[63,186,295,400]
        for xx,label in zip(xs,["Pair of histories","Timetable  S","S differs from L","Line  L"]):
            txt(c,xx,107,label,"SansB",10.1,"center")
        line(c,0,98,W,98,.55,LIGHT)
        for i,(a,b) in enumerate([(0,1),(0,3),(2,1),(2,3)]):
            yy=83-i*21
            txt(c,xs[0],yy-3,f"{a:02b}  versus  {b:02b}","Sans",10,"center")
            for f,xx in zip((lambda n:n//2,lambda n:(n//2)^(n%2),lambda n:n%2),xs[1:]):
                if f(a)!=f(b): strong(c,xx,yy,3.4,ACC,ACC)
                else:line(c,xx-4,yy,xx+4,yy,.82,LIGHT)
        txt(c,W/2,2,"A filled dot marks an observation that distinguishes the two histories.","SansI",9.3,"center",MUTE)
    elif key=="trace":
        # Each panel follows one conflicting pair, left to right.
        mid=W/2
        line(c,mid,1,mid,87,.55,LIGHT)
        for left,label,entry,exit_label,stage in [
            (0,"Failed errand",("0","0"),"0","j = 0"),
            (mid+12,"Eligibility summary",("(1, 1)","(1, 0)"),"1","j = 1")]:
            panel=mid-24
            txt(c,left+panel/2+6,80,label,"BookB",10.6,"center")
            a,b,d=left+26,left+101,left+184
            for xx,s in [(a,"History"),(b,"First record"),(d,"Summary")]:
                txt(c,xx,63,s,"Sans",9.25,"center",MUTE)
            for name,yy in [("u",47),("v",8)]:
                txt(c,a-8,yy-3,name,"BookI",10,"right")
                strong(c,a,yy,2.3)
            ym=27.5
            if entry[0]==entry[1]:
                for yy in [47,8]:
                    line(c,a+3,yy,b-2,ym,.75,MUTE)
                strong(c,b,ym,3,ACC,ACC)
                txt(c,b,ym+7,entry[0],"SansB",10,"center")
                txt(c,b,ym-15,stage,"BookI",9.3,"center",ACC)
                arrow(c,b+5,ym,d-5,ym,MUTE)
            else:
                for k,yy in enumerate([47,8]):
                    arrow(c,a+4,yy,b-18,yy,MUTE)
                    txt(c,b,yy-3,entry[k],"SansB",10,"center")
                    line(c,b+18,yy,d-2,ym,.75,MUTE)
                txt(c,d,ym-15,stage,"BookI",9.3,"center",ACC)
            strong(c,d,ym,3,ACC,ACC)
            txt(c,d,ym+7,exit_label,"SansB",10,"center")
    c.restoreState()
FH={"perspective":112,"memory":109,"pairs":119,"trace":90}
math_parser=MathTextParser("path")
@cache
def parse_eq(e):
    f=FontProperties(size=13,math_fontfamily="stix")
    res=math_parser.parse("$"+e+"$",72,prop=f)
    if res.width>W-46:raise ValueError((e,res.width))
    return res
def draw_eq(c,e,num,top):
    q=parse_eq(e)
    for glyph in q.glyphs:
        ft,size,index,*rest=glyph
        dx,dy=rest[-2:]
        name=Path(ft.fname).stem
        if name not in pm.getRegisteredFontNames(): pm.registerFont(TTFont(name,ft.fname))
        if index not in pm.getFont(name).face.charToGlyph:raise ValueError((index,name))
        txt(c,(PW-q.width)/2+dx,top-q.height+q.depth+dy,chr(index),name,size)
    for x,y,w,h in q.rects:
        c.setFillColor(C(BLACK));c.rect((PW-q.width)/2+x,top-q.height+q.depth+y,w,h,stroke=0,fill=1)
    txt(c,PW-M,top-q.height/2-3.5,'('+num+')',"Book",10.2,"right")
def inline(s):
    s=html.escape(s,quote=False).replace("AA ","AA&#160;").replace('  \n','<br/>')
    s=re.sub(r"\[([^]]+)\]\(([^)]+)\)",r'<a href="\2" color="#144d52">\1</a>',s)
    s=re.sub(r"\*\*(.+?)\*\*",r"<b>\1</b>",s)
    s=re.sub(r"\*([^*]+?)\*",r"<i>\1</i>",s)
    return s.replace("□",'<font name="Sans">&#9633;</font>')
def para(s,font,pt,leading,justify=False,col=BLACK):
    return Paragraph(inline(s),ParagraphStyle("text",fontName=font,fontSize=pt,leading=leading,textColor=C(col),alignment=TA_JUSTIFY if justify else TA_LEFT,splitLongWords=False,spaceShrinkage=.08,allowWidows=1))
def table(c,body,n,top):
    t=[i.strip('|').split('|') for i in body.splitlines() if '---' not in i]
    widths=({4:[.46,.18,.18,.18],11:[.225,.343,.432],13:[.233,.1,.119,.286,.262],14:[.34,.185,.25,.225],17:[.231,.322,.447]})[n]
    widths=[z*W for z in widths]
    h=0
    if c:line(c,M,top,W+M,top,.93)
    for r,row in enumerate(t):
        pp=[]
        for j,s in enumerate(row):
            p=para(s.strip(),"SansB" if (not r or (n in (11,17) and not j)) else "Sans",9.85 if n!=11 else 10.15,12.6)
            wh=p.wrap(widths[j]-12,500)
            pp.append((p,wh[1]))
        rh=max(y for p,y in pp)+(11 if n==11 else 10)
        if c:
            x=M
            for j,(p,ph) in enumerate(pp):
                p.drawOn(c,x+5,top-h-rh*.5-ph*.5)
                x+=widths[j]
            line(c,M,top-h-rh,M+W,top-h-rh,.8 if r in (0,len(t)-1) else .43,BLACK if r in (0,len(t)-1) else LIGHT)
        h+=rh
    return h
def compose(c,n,parts,pt=11.35,lead=15.5,gap=8.5):
    top=PH-72
    if n==1:
        if c:
            line(c,M,top+5,M+W,top+5,1.95)
            txt(c,PW/2,top-36,parts[0][2:],"BookB",27,"center")
            txt(c,PW/2,top-61,parts[1].strip('*'),"BookI",13.6,"center")
            line(c,M,top-78,M+W,top-78,.78)
            txt(c,PW/2,top-104,"Kevin T.N","BookB",12.3,"center")
            txt(c,PW/2,top-120,"Epistemologist, Viet Nam","Sans",10.6,"center",MUTE)
        parts=parts[3:]
        top-=139
    abstract=False
    for k,s in enumerate(parts):
        if s.startswith("## "):
            abstract=False
            if k:top-=8
            p=para(s[3:].replace("   ","\u00a0\u00a0"),"BookB",17.1,21.3)
            hh=p.wrap(W,110)[1]
            if c:p.drawOn(c,M,top-hh)
            top-=hh+12
        elif s.startswith("### "):
            if s=="### Abstract":
                if c:txt(c,PW/2,top-10,"Abstract","BookB",11.8,"center")
                top-=18;abstract=True
            else:
                if k:top-=4
                if c:txt(c,M,top-10.9,s[4:],"BookB",12.1)
                if pm.stringWidth(s[4:],"BookB",12.1)>W:raise ValueError(s)
                top-=19
        elif s.startswith("$$"):
            expr,num=re.fullmatch(r'\$\$ (.+?) \\tag\{(\d+)\} \$\$',s).groups()
            eq=parse_eq(expr)
            if c:draw_eq(c,expr,num,top-4)
            top-=eq.height+gap+7
        elif s.startswith("|"):
            top-=2
            top-=table(c,s,n,top)+5
        elif s.startswith("!["):
            caption,key=re.fullmatch(r'!\[(.+)\]\(figures/(.+).svg\)',s).groups()
            top-=FH[key]+2
            if c:drawfig(c,key,M,top)
            caption=caption.replace("Figure ","**Figure ",1).replace(". ",".** ",1)
            p=para(caption,"Sans",9.85,12.35,False,MUTE);h=p.wrap(W,200)[1]
            if c:p.drawOn(c,M,top-h-6)
            top-=h+gap+11
        else:
            x=M
            if s.startswith("*Table "):
                p=para(s.strip("*").replace("Table ","**Table ",1).replace(". ",".** ",1),"Sans",9.85,12.4,False,MUTE)
            elif s.startswith("**Keywords"):
                p=para(s.replace("   ","\u00a0\u00a0"),"Sans",9.6,12.2,False,MUTE)
            elif abstract:
                x=M+18
                p=para(s,"Book",10.65,14.5,True)
            else:p=para(s,"Book",pt,lead,n<18)
            hh=p.wrap(PW-2*x,1000)[1]
            if c:p.drawOn(c,x,top-hh)
            top-=hh+gap
    return round(top+gap,1)
def run():
    chunks=re.split(r'<!-- page: (.*?) -->\s*', (ROOT/"manuscript.md").read_text(encoding="utf-8"))[1:]
    pdf=Canvas(str(PDF),pagesize=A4,pageCompression=1,invariant=1)
    pdf.setTitle("What a Concept Leaves Out")
    pdf.setAuthor("Kevin T.N")
    pdf.setSubject("Evidence and Practical Value in Kant’s Judgments about People")
    pdf.setCreator("Kevin T.N")
    pdf.setViewerPreference("DisplayDocTitle","true")
    for n,(label,body) in enumerate(zip(chunks[::2],chunks[1::2]),1):
        blocks=body.strip().split("\n\n")
        name=next(p.lstrip("# ").replace("   ","  ") for p in blocks if p.startswith("#"))
        pdf.bookmarkPage("p"+str(n));pdf.addOutlineEntry(name,"p"+str(n))
        if n>1:
            txt(pdf,M,PH-43,"KEVIN T.N","SansB",8.9,"left",MUTE)
            txt(pdf,PW-M,PH-43,label,"BookI",9.3,"right",MUTE)
            line(pdf,M,PH-52,PW-M,PH-52,.42,LIGHT)
        txt(pdf,PW/2,38,str(n),"Book",10.1,"center")
        base=11.65 if n<14 else 11.3
        test=compose(None,n,blocks,base,15.65,8.6)
        for pt,lead,gap in [(base,16.55,10.5),(base,16.25,9.6),(base,16.05,8.6),(base,15.8,7.7),(base-.25,15.65,8.6),(base-.25,15.45,7.4),(base-.3,15.1,6.8),(base-.4,15.1,7.3),(base-.55,14.65,6.8)]:
            if compose(None,n,blocks,pt,lead,gap)>=71:break
        bot=compose(pdf,n,blocks,pt,lead,gap)
        print(n, label, "bottom",bot,"initial",test,"size",round(pt,2),lead)
        pdf.showPage()
        if bot<67: raise ValueError(f"Page {n} exceeds the text area.")
    pdf.save()
    # Do not publish the dummy calendar date of invariant ReportLab builds.
    with fitz.open(PDF) as original:
        original.set_metadata({k:v for k,v in original.metadata.items()
                               if k in ("author","title","subject","creator","producer")})
        normalized=original.tobytes(garbage=3,deflate=True,no_new_id=True)
    PDF.write_bytes(normalized)
    for key,h in FH.items():
        paper=TMP/(key+".pdf")
        c=Canvas(str(paper),pagesize=(W,h+3),invariant=1)
        drawfig(c,key,0,1);c.showPage();c.save()
        with fitz.open(paper) as d:
            (FIG/(key+".svg")).write_text(d[0].get_svg_image(),encoding="utf-8")
if __name__=="__main__":
    run()
