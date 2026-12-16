import os,csv,json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib import patches as pa
from matplotlib.ticker import LogLocator
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.colors import ListedColormap
import numpy as np
os.chdir(Path(__file__).resolve().parent)
ink='#122941';teal='#006C63'; jade='#0a907c';ice='#DDf2EC';rust='#B04E23';gold='#C07923';gray='#546579';blue='#3b628b';pale='#d5e1e9'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.labelcolor':ink,'axes.titlecolor':ink,'text.color':ink,'xtick.color':ink,'ytick.color':ink,'axes.edgecolor':pale,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
def fig(n):
    plt.savefig(n+'.pdf',bbox_inches='tight',pad_inches=.04);plt.close()
def line(a,x,y,x1,y1,c=ink,w=.65):a.plot([x,x1],[y,y1],c=c,lw=w)
def box(a,x,y,w,h,c,ec='none',lw=.5):a.add_patch(pa.Rectangle((x,y),w,h,facecolor=c,edgecolor=ec,lw=lw))
def label(a,x,y,s,c=ink,fs=8,b=False,ha='center',**k):a.text(x,y,s,color=c,fontsize=fs,ha=ha,va='center',weight='bold' if b else 'normal',**k)
def dim(a,x,y,x1,y1,s,fs=7.7):
    a.annotate('',(x,y),(x1,y1),arrowprops=dict(arrowstyle='<->',lw=.55,color=gray,shrinkA=0,shrinkB=0))
    label(a,(x+x1)/2,(y+y1)/2,s,gray,fs,b=True,rotation=(90 if x==x1 else 0),bbox=dict(fc='white',pad=1.0,ec='none'))
def raw(a,x0,x1,y0,y1):
    a.set(xlim=(x0,x1),ylim=(y0,y1));a.axis('off')
t=json.load(open('../physics/tables.json'))
f,a=plt.subplots(figsize=(7,2.85))
raw(a,0,10,0,4.0)
for x,left in [(0.15,True),(5.35,False)]:
    label(a,x,3.73,'MASK 11   /   Gaps in 1, 2, 4' if left else 'MASK 13   /   Gaps in 1, 3, 4',ink,10,True,'left')
    for i in range(4):
        y=3.21-i*.7
        for offs,h,c in [(0,.09,rust),(.09,.16,blue),(.25,.05,'#c5dce9'),(.3,.16,teal),(.55,.065,gray)]:
            box(a,x,y-offs-h,3.16,h,c)
        present=i in (0,3,1 if left else 2)
        box(a,x,y-.55,3.16,.09,'#FFC566' if present else teal)
        if present:line(a,x+3.22,y-.5,x+3.45,y-.5,gold,1.3)
        label(a,x+3.55,y-.37,str(i+1)+('  GAP' if present else ''),rust if present else gray,7.7,True,'left')
    label(a,x,.12,'Cu face above   /   Al face below',gray,7.7,False,'left')
fig('swap')
f,a=plt.subplots(figsize=(7.1,2.36))
for i,(x,y,col) in enumerate([(-2.477,-1.452,teal),(-1.21,-.560,rust)]):
    a.plot([x-.09,y+.09],[1-i]*2,lw=21,alpha=.19,c=col,solid_capstyle='butt')
    a.plot([x,y],[1-i]*2,lw=8,c=col,solid_capstyle='butt')
    for j in (x-.09,y+.09):label(a,j,1-i+.31,f'{j:.3f}',col,8,True)
a.set_yticks([0,1],['Mask 13','Mask 11']);a.set_ylim(-.43,1.6);a.set_xlim(-2.83,-.28)
a.axvline(-1.33,c=gray,lw=1,ls='--');a.set_xlabel('Real part of mean velocity ratio   /   12 kHz, driven from Cu')
a.set_axisbelow(True);a.grid(axis='x',lw=.4,c=pale)
f.tight_layout()
fig('slow')
f,ax=plt.subplots(1,2,figsize=(7.25,3.18))
for k,a in enumerate(ax):
 seen=set()
 for mask,lr in enumerate(t['4']['high']):
    x,y,r=np.array(lr[k])*1e-6
    i=(mask.bit_length() if k else (mask&-mask).bit_length())
    if i in seen:continue
    seen.add(i);col=[gray,rust,blue,teal,gold][i]
    a.add_patch(pa.Circle((x,y),r+.0485,fc=col,ec=col,lw=1,alpha=.15))
    a.add_patch(pa.Circle((x,y),r,fc='none',ec=col,lw=1))
    label(a,x,y+(.21 if i else -.22),str(i or 'clear'),col,8,True)
    a.plot([x],[y],'.',ms=5,c=col)
 a.set_xlim(-1.21,1.23);a.set_ylim(-.25,1.34);a.set_aspect('equal');a.grid(c=pale,lw=.4)
 a.set_title(['Cu end   /   first gap','Al end   /   last gap'][k],loc='left',weight='bold',fontsize=10)
 a.set_xlabel('Real');a.set_ylabel('Imaginary')
f.tight_layout()
fig('fans')
f,a=plt.subplots(figsize=(7.2,2.36));raw(a,0,12,0,3.95)
for k,x in enumerate((.2,3.2)):
 label(a,x,3.7,['Twin corners','Centered null'][k],ink,8.8,True,'left')
 box(a,x,.56,2.65,2.65,ice,teal)
 if not k:
    box(a,x,.56,.53,.53,rust);box(a,x+2.12,2.68,.53,.53,rust)
 else:
    w=2.65*np.sqrt(.08);box(a,x+(2.65-w)/2,.56+(2.65-w)/2,w,w,rust)
 line(a,x,1.885,x+2.65,1.885,gray,.4);line(a,x+1.325,.56,x+1.325,3.21,gray,.4)
 label(a,x+1.325,.26,'8% of face',gray,7.7)
label(a,6.65,3.7,'Signed pressure weight',ink,8.8,True,'left')
grid=np.cos(np.linspace(0,np.pi,160)); a.imshow(2*np.outer(grid,grid),extent=[6.65,9.3,.56,3.21],origin='lower',cmap='BrBG',vmin=-2,vmax=2)
for x,y,s in [(7.1,.98,'+'),(8.85,2.79,'+'),(7.1,2.79,'−'),(8.85,.98,'−')]:label(a,x,y,s,'white',12,True)
label(a,7.98,.26,'Mode (1, 1)',gray,7.7)
for y,s in [(2.55,'Same sign'),(2.17,'at opposite'),(1.79,'corners')]:label(a,9.74,y,s,teal,8.7,True,'left')
fig('twins')
f,a=plt.subplots(figsize=(7.3,2.62));raw(a,0,18,0,6.5)
for x in [2.2,9.35]:
    box(a,x,1.7,6.45,3.25,pale,gray)
    box(a,x,2.55,6.45,1.55,'#EFFAFE',blue)
    dim(a,x,5.52,x+6.45,5.52,'20 mm water path')
for x in (.85,15.8):box(a,x,1.25,1.35,4.1,teal)
for x in (1.525,16.475):label(a,x,3.3,'Ø19 mm', 'white',8.4,True,rotation=90)
for x in (5.42,12.6):label(a,x,3.3,'10 × 10 mm bore',blue,8.5,True)
box(a,8.65,1.4,.7,3.9,rust)
line(a,9,1.4,9,.74,rust)
label(a,9,.36,'Sealed cassette   /   reference planes at exposed Cu and Al',rust,8.2,True)
label(a,9,6.18,'Opposed water columns   /   stainless steel body, 50 mm square',ink,9,True)
fig('bench')
f,a=plt.subplots(figsize=(7.3,2.35))
for x0,c,label0 in [(0,teal,'Planar reflections'),(1,rust,'Twin patch modes'),(2,blue,'Air velocity ratio')]:
 y=[[.000918,.000318],[.004767,.002963,.001757],[.00000433,.00000109]][x0]
 a.semilogy(np.arange(len(y))+1,y,'o-',ms=4,c=c,label=label0)
a.set_xticks([1,2,3],['First refinement','Second','Third (patch only)'])
a.set_ylabel('Max. change   /   upper rounding');a.set_ylim(5e-7,.012)
a.legend(frameon=False,fontsize=8,loc='center right');a.grid(lw=.35,c=pale)
f.tight_layout();fig('grid')
