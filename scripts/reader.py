"""Render the optional two-page reader. Requires ReportLab and DejaVu fonts."""
import os
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import simpleSplit
from reportlab.lib.pagesizes import A4
root=Path(__file__).resolve().parents[1]
fontpath=Path(os.environ.get('DEJAVU_DIR','/usr/share/fonts/truetype/dejavu'))
for alias,f in [('body','Sans'),('bold','Sans-Bold'),('mono','SansMono'),('display','Serif')]:
    fm.registerFont(TTFont(alias,str(fontpath/('DejaVu'+f+'.ttf'))))
doc=canvas.Canvas(str(root/'papers'/'Nullspace-Brief.pdf'),pagesize=A4,invariant=1)
doc.setTitle('NULLSPACE | A field guide to the five papers')
doc.setAuthor('NULLSPACE contributors')
W,H=A4
black='#10171F';green='#006B5A';pale='#E6F4EE';grey='#435468';line='#C9D4DA';white='#FFFFFF';orange='#A0411E'
def fill(c):doc.setFillColor(HexColor(c))
def text(x,y,s,size=10,f='body',col=black,anchor='left'):
    fill(col);doc.setFont(f,size)
    {'left':doc.drawString,'mid':doc.drawCentredString,'right':doc.drawRightString}[anchor](x,H-y,s)
def block(y,s,size=10.2,x=47,w=501,lead=15,f='body',c=black):
    for row in simpleSplit(s,f,size,w):
        text(x,y,row,size,f,c);y+=lead
    return y
def box(x,y,w,h,c):
    fill(c);doc.rect(x,H-y-h,w,h,stroke=0,fill=1)
def hdr(n,theme):
    text(47,42,'NULLSPACE',13,'bold')
    text(W-47,42,theme+'    /    0'+str(n),8.4,'mono',green,'right')
    box(47,56,W-94,1.2,black);box(47,790,W-94,.65,line)
    text(47,808,'AI-assisted research drafts   /   No measured hardware or clinical data',8.3,'body',grey)
    text(W-47,808,'CC BY 4.0',8.3,'mono',grey,'right')
hdr(1,'READER’S GUIDE')
text(47,103,'What can the boundary see?',29,'display')
block(134,'A unique answer can still be too small to measure. These five papers ask how close two different interiors can look from outside, then change the experiment to pull them apart.',11.3,lead=17)
box(47,182,W-94,43,black)
for x,s in [(61,'5 PAPERS'),(181,'203 PAGES'),(316,'87 CORE LEAN MODULES')]:text(x,208,s,10,'mono',white)
rows=[
('Resistor grids','52','44','The closest pair of single openings separates at order n⁻³ with full boundary access. With a fixed number of ordinary pairs, the ceiling falls to n⁻⁵. Unknown partial losses can reduce it to n⁻⁶.'),
('Two currents','91','14','How many finite electrodes suffice when each contact is unknown? For K separated balls at known electrode sites, the draft gives a sharp local count of 5K + 4 under its small-pad assumptions.'),
('Finite pads and drifting contacts','20','7','The same data can fit opposite inclusions exactly in specified finite head models. In a designed four-layer conductor, four top-side drives locate a single severe link fault at a bounded 50 dB error.'),
('Depth limits and coded monitors','22','11','For insulated prisms with matched integrated resistance, the end signal can decay exponentially with burial depth. A coded test structure assigns distinct responses to two windows.'),
('Through the stack','18','11','Exchanging leaves on ideal shared tabs changes no electrical measurement. Changing the load and reading two face velocities can distinguish two hidden film positions. Turn the page for the test.')]
for i,(title,pages,n,summary) in enumerate(rows):
    y=259+89*i
    text(47,y,'0'+str(i+1),12,'mono',green);text(83,y,title,12,'bold');text(W-47,y,pages+' pp   /   '+n+' Lean',8.9,'mono',grey,'right')
    end=block(y+19,summary,9.65,83,465,14,c=grey)
    assert end<=y+76
    box(47,y+64,W-94,.6,line)
text(47,710,'What a proof covers',12,'bold',green)
block(731,'Lean checks selected finite claims, algebraic implications and decoder logic. The analytical arguments and their physical hypotheses still need independent review. Simulations test declared models. The industrial drawings describe proposed hardware.',9.65,lead=14)
doc.showPage()
hdr(2,'ONE PAIR TO AUDIT')
text(47,103,'A defect behind two others',29,'display')
block(133,'Four leaves share ideal electrical tabs. Each gold band marks a full-area gas film. Exchange the middle two leaves. Can you tell which one moved?',11.2,lead=17)
for x,m,indices in [(47,11,(1,2,4)),(308,13,(1,3,4))]:
    text(x,204,'MASK '+str(m)+'    /    '+', '.join(map(str,indices)),10,'mono',green)
    for j in range(1,5):
        y=219+22*(j-1)
        box(x,y,206,16,black);box(x,y+10,206,3.3,'#FFD064' if j in indices else '#47707C')
        text(x+218,y+11,str(j),9,'mono',grey)
text(47,324,'Cu face above, Al face below. Vertical distances are schematic.',8.5,'body',grey)
for y,head,s in [
(359,'01   Shared electrical tabs','Both stacks present the same sum of branch admittances at every frequency. Both are nominally 998.2 µm thick. A caliper confirms three films here and cannot select the middle position.'),
(440,'02   Reflection through water','At 350 kHz, the two nominal reflection vectors reach a common noisy record at about 122.05 dB relative to unit incident pressure. Either configuration can therefore explain that record at 60 dB.'),
(521,'03   Velocity in air','At 12 kHz, drive the Cu face and average each face’s complex velocity with the same positive direction. Divide the Cu mean by the Al mean. The real parts remain separated under the modeled load, physical discrepancy and readout bounds.')]:
    text(47,y,head,12,'bold',green)
    assert block(y+19,s,9.95,lead=14,c=grey)<y+80
box(47,593,501,89,pale)
for j,(m,a,b,c) in enumerate([(11,-2.567,-1.362,green),(13,-1.300,-.470,orange)]):
    y=618+j*34
    text(61,y+3,'Mask '+str(m),9.2,'bold',c)
    l=128+(a+2.7)*174;r=128+(b+2.7)*174
    box(l,y-6,r-l,12,c);text((l+r)/2,y+2.7,f'{a:.3f} to {b:.3f}',8.3,'bold',white,'mid')
text(47,710,'Try to falsify it',12,'bold',green)
block(731,'Check the two signed intervals on page 9 of Paper 5. Then inspect the rear-load and uncertainty gates on page 16. The 40 dB benchmark applies to normalized data. Raw instrument accuracy, the sealed gaps and the physical error budget remain unverified.',9.65,lead=14)
doc.showPage()
doc.save()
