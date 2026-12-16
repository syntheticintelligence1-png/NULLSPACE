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
def codebars(a):
    raw(a,-.5,51,-.9,13)
    for k in range(4):
        y=9.3-2.78*k
        for i,(x,w,c) in enumerate([(0,2,gold),(2,10,pale),(12,8,jade if k&1 else pale),(20,8,pale),(28,8,blue if k&2 else pale),(36,10,pale),(46,2,gold)]):
            box(a,x,y,w,1.73,c,'white',.8)
        label(a,49.2,y+.865,['0','A','B','AB'][k],ink,8,True,'left')
    for x,s in [(1,'Cu'),(16,'Site A'),(32,'Site B'),(47,'Cu')]:
        label(a,x,12.1,s,ink,8,True)
    for x in (0,12,20,28,36,48): label(a,x,-.10,x,gray,7)
f,(a,b)=plt.subplots(1,2,figsize=(8.3,2.65),gridspec_kw={'width_ratios':[1.2,1],'wspace':.21})
codebars(a)
a.set_title('Two buried windows on each rail',loc='left',fontweight='bold',fontsize=10,pad=8)
a.set_xlabel('Position along rail (mm)')
D=json.load(open('../engine/bands.json')); q=next(t for t in D if t['k']==8.7 and t['Rin']==100000)
for i,((l,h),c,s) in enumerate(zip(q['50'],[gray,jade,blue,ink],['0','A','B','AB'])):
    b.plot([l*.00075,h*.00075],[3-i,3-i],lw=9,c=c,solid_capstyle='butt')
    b.plot((22+2/8.7+12*i)*.075,3-i,'|',color='white',ms=10)
b.set(xlim=(1.15,5.05),ylim=(-.6,3.6),yticks=np.arange(4),yticklabels=['AB','B','A','0'])
b.grid(axis='x',color=pale,lw=.5);b.set_axisbelow(True);b.set_xlabel('Apparent resistance  (mΩ)')
b.set_title('Separate readings at 50 dB',loc='left',fontweight='bold',fontsize=10,pad=8)
fig('rail')
f,(a,b)=plt.subplots(1,2,figsize=(8.3,2.8),gridspec_kw={'wspace':.3})
for k,y,col in [(1,0,teal),(3,1,blue),(8.7,2,gold)]:
    q=next(t for t in D if t['k']==k and t['Rin']==100000)
    for i,(l,h) in enumerate(q['50']):
        a.plot([l/100,h/100],[y]*2,lw=10,solid_capstyle='butt',c=col)
a.set(yticks=[0,1,2],yticklabels=['1','3','8.7'],ylim=(-.55,2.55),ylabel='Core / cap resistivity',xlabel='Transfer  (normalized units)')
a.set_title('Four code intervals at 50 dB',fontweight='bold',loc='left')
q=next(t for t in D if t['k']==1 and t['Rin']==100000)
for ii,db in enumerate(['40','45','50','55','60']):
    for j,c in [(2,blue),(3,teal)]:
        l,h=q[db][j]
        b.plot([l/100,h/100],[ii+(.07 if j==3 else -.07)]*2,lw=6,solid_capstyle='butt',c=c)
b.set(yticks=range(5),yticklabels=[40,45,50,55,60],xlim=(51.45,53.1),ylim=(-.6,4.6),ylabel='SNR (dB)',xlabel='Apparent transfer near first overlap')
b.set_title('Copper   /   B versus AB',fontweight='bold',loc='left')
for t in (a,b):t.grid(axis='x',color=pale,lw=.6);t.set_axisbelow(True)
fig('margin')
f,(a,b)=plt.subplots(1,2,figsize=(8.3,2.6),gridspec_kw={'width_ratios':[1,1.35],'wspace':.3})
M=np.array([[int(v) for v in row[1:]] for row in list(csv.reader(open('../layout/guard.csv')))[1:]])
a.imshow(M[:16].T,cmap=ListedColormap([pale,teal]),aspect='auto',interpolation='none')
a.set(yticks=range(6),xticks=[0,3,7,11,15],ylabel='Test index',xlabel='First 16 of 64 addresses')
a.set_title('Binary guard voltages',fontweight='bold',loc='left')
d=list(csv.DictReader(open('../volume/bridge.csv')))
for rb,col,t in [(1e4,rust,'Strong link'),(1e8,blue,'Weak link')]:
    v=sorted(float(r['y_real']) for r in d if float(r['Rb'])==rb and float(r['source_leakage'])==0 and r['sense']=='open')
    b.semilogy(v,lw=2.5,c=col,label=t)
b.axhline(3e-5,color=ink,ls='--',label='Trip level',lw=1)
b.set(ylim=(4e-9,2e-4),ylabel='Normalized power',xlabel='Pair rank within each load')
b.set_title('Floating sensors   /   2,825 pairs',fontweight='bold',loc='left')
b.legend(loc='center right',frameon=False,fontsize=8)
fig('guard')
f,(a,b)=plt.subplots(1,2,figsize=(8.3,2.7),gridspec_kw={'width_ratios':[1,1.2],'wspace':.33})
raw(a,-.1,23,-2.5,12.5);a.set_aspect('equal')
for x in [0,12]:
    box(a,x,0,10,10,ice,teal,1)
box(a,0,0,2.5,10,rust)
box(a,14.25,2.25,5.5,5.5,rust)
label(a,5,11.6,'Edge stripe',ink,9,True)
label(a,17,11.6,'Internal square',ink,9,True)
label(a,5,-1.6,'2.5 × 10 mm',gray,8)
label(a,17,-1.6,'5.5 × 5.5 mm',gray,8)
b.axvspan(46.53,58.487,color=ice)
b.axvline(58.6,ls='--',color=rust,lw=1.4)
for i,(name,v,c) in enumerate([('Intact maximum',58.487,teal),('Stripe minimum',58.723,rust),('Square minimum',59.81,rust)]):
    b.plot(v,2-i,'o',c=c,ms=8)
    label(b,v-.08,2-i,name,ink,8,True,'right')
b.set(yticks=[],ylim=(-.55,2.55),xlim=(56.72,60.15),xlabel='In-phase resistance  (Ω)')
b.set_title('Worst-case bounds at 40 dB',loc='left',fontweight='bold')
fig('battery')

# Bench drawings
f,a=plt.subplots(figsize=(8.2,4.18))
raw(a,-11,113,-9,62);a.set_aspect('equal')
a.add_patch(pa.Polygon([(0,0),(56,0),(56,56),(2,56),(0,54)],fc='#f0f4f7',ec=ink,lw=1))
for x in [3,53]:
    for y in [3,53]:a.add_patch(pa.Circle((x,y),1.7,ec=ink,fc='white'))
for r in csv.DictReader(open('../layout/placement.csv')):
    x,y,j=[int(r[q]) for q in ('cx','cy','rail')]
    box(a,x-1.03,y-1.03,2.06,2.06,'white',ink,.55)
    label(a,x,y+1.97,j,gray,4.6)
for x in [0,56]:line(a,x,-1,x,-7,pale)
dim(a,0,-5,56,-5,'56.00')
dim(a,-5,0,-5,56,'56.00')
label(a,28,60,'Guide   /   world +X to right, +Y up',teal,9,True)
line(a,49,49,62,49,ink);line(a,62,49,70,43,ink)
label(a,87,60,'End contact detail',teal,9,True)
box(a,70,12,34,34,'#f5dfbc',gold,.8)
for i,x in enumerate([70,91.25]):
    box(a,x,12,12.75,34,'none',rust,.85)
    box(a,x+2.125,16.25,8.5,25.5,[teal,blue][i])
    label(a,x+6.375,29,'FS'[i],'white',12,True)
dim(a,70,50,104,50,'2.000')
dim(a,70,8,82.75,8,'0.75',7)
dim(a,82.75,8,91.25,8,'0.50',7)
dim(a,91.25,8,104,8,'0.75',7)
label(a,87,1,'Probe shoes   0.50 × 1.50',ink,8,True)
label(a,87,-3.5,'Bare copper in the gap',gray,8)
fig('guide')
f,a=plt.subplots(figsize=(8.2,2.4));raw(a,-1,50,-3,11)
for i,(z,w,c,s) in enumerate([(0,2,gold,''),(2,10,pale,'CuNi'),(12,8,teal,'A'),(20,8,pale,'CuNi'),(28,8,blue,'B'),(36,10,pale,'CuNi'),(46,2,gold,'')]):
    box(a,z,2,w,2,c,ink,.4)
    label(a,z+w/2,3,s,'white' if i in [2,4] else ink,8,True)
for z in [3,41]:
    box(a,z,-.2,4,2.15,'#a6b8ca',ink,.5);box(a,z,4.05,4,2.15,'#a6b8ca',ink,.5)
    label(a,z+2,-1.3,'Guide',gray,8)
for t in [0,2,12,20,28,36,46,48]:
    line(a,t,4.3,t,7,pale);label(a,t,7.6,t,ink,8)
dim(a,0,9.8,48,9.8,'48.000 overall')
label(a,24,-1.4,'Positions in mm from the force-positive end',gray,8)
fig('section')
f,(a,b)=plt.subplots(1,2,figsize=(8.2,2.65),gridspec_kw={'width_ratios':[1,1.03],'wspace':.34})
xx=np.linspace(0,6,150)
a.semilogy(xx,1.5*4.869*np.exp(-2*np.pi*xx),color=teal,lw=2.4)
a.plot([6],[3.1e-16],'o',color=rust)
a.set(xlabel='Unchanged end length / width',ylabel='Map difference bound',ylim=(1e-17,20),yticks=[1,1e-4,1e-8,1e-12,1e-16])
a.grid(color=pale,lw=.6);a.set_title('Equal integrated resistance',loc='left',fontweight='bold')
raw(b,-3.1,25,-.4,11.5)
for i,(u,v,txt) in enumerate([([1,1,1],[1.5,1,.5],'Nominal / cancelling changes'),([4,1,1],[1,4,1],'Site A / wrong location'),([1,1,7],[4,1,4],'Site B / two faults')]):
    y=10.8-3.85*i
    label(b,-3,y,txt,ink,8,True,'left')
    for j,w in enumerate([u,v]):
        box(b,-3,y-1.42-j*1.1,28,.95,'#e5edf1')
        for k,z in enumerate(w):
            box(b,1+k*7,y-1.42-j*1.1,6,.95,{1.5:gold,.5:blue,1:pale,4:teal,7:ink}[z])
            label(b,4+k*7,y-.945-j*1.1,str(z),ink if z==1 else 'white',7,True)
fig('depth')
# Conductance bottleneck and magnitude envelope
f,(a,b)=plt.subplots(1,2,figsize=(8.5,2.64),gridspec_kw={'width_ratios':[1.12,1],'wspace':.2})
raw(a,-1,30,-.5,12)
for y,txt,cuts in [(8.6,'Clean',[]),(5.1,'One',[(6,4,0)]),(1.6,'Two',[(4,2,0),(17,2,1)])]:
    box(a,0,y-.49,24,3.0,'#e7edf2')
    box(a,0,y,24,2.,teal)
    for x in [0,23]:box(a,x,y,1,2,gold)
    for x,w,r in cuts:box(a,x,y+.75*r,w,1.25,'#e7edf2')
    label(a,25,y+1,txt,ink,8,True,'left')
for x in (0,6,12,18,24): label(a,x,.36,str(2*x),gray,7)
a.set_title('W in silicon   /   depth in μm',fontweight='bold',loc='left',fontsize=10)
b.set_title('Worst-case magnitude bounds',fontweight='bold',loc='left',fontsize=10)
b.set(xlim=(24.57,25.86),ylim=(-.58,2.6),yticks=[0,1,2],yticklabels=['60','50','40'],xlabel='Loaded reading in 27 mΩ units',ylabel='dB',xticks=[24.6,24.9,25.2,25.5,25.8])
b.axvline(25.20,c=ink,ls='--',lw=1)
b.grid(axis='x',color=pale,lw=.58)
b.set_axisbelow(True)
for j,(left,right) in enumerate([(24.84968,25.56149),(24.90315,25.50594),(25.07221,25.33030)]):
    line(b,24.57,j,left,j,teal,5)
    line(b,right,j,25.86,j,rust,5)
    label(b,left,j+.20,f'{left:.3f}',teal,7.7,True)
    label(b,right,j+.20,f'{right:.3f}',rust,7.7,True)
fig('neck')
