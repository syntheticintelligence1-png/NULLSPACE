from pathlib import Path
import numpy as np, json, csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from matplotlib.patches import Polygon,Circle
from itertools import product
import os
os.chdir(Path(__file__).resolve().parent)
ink='#15283B'; muted='#4b6375'; teal='#00796e'; gold='#b96915'; grid='#dce3e5'; red='#b34336'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.labelcolor':muted,'axes.titlecolor':ink,'text.color':ink,'axes.edgecolor':grid,'xtick.color':muted,'ytick.color':muted,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
def finish(name):
    plt.savefig(name+'.pdf',bbox_inches='tight',pad_inches=.03);plt.close()
def style(a):
    a.grid(axis='y',color=grid,linewidth=.6)
    a.set_axisbelow(True);a.tick_params(length=0,pad=5)
    a.set_ylim(-3,103);a.set_yticks([0,25,50,75,100]);a.yaxis.set_major_formatter(PercentFormatter(xmax=100))
    a.set_xlabel('Signal-to-noise ratio  (dB)')
def series(a,x,y,col,lab):
    a.plot(x,y,'o-',ms=4,linewidth=1.8,label=lab,color=col)
fig,(a,b)=plt.subplots(1,2,figsize=(8.1,2.75),gridspec_kw={'wspace':.37})
summary=json.load(open('../engine/evaluation.json'))
for key,c,t in [('U',gold,'All terminals'),('Y',teal,'Passive only')]:
    rows=[r for r in summary['curves'] if r['source']==key]
    series(a,[r['db'] for r in rows],[r['matched_pairs_overlap']*100/192 for r in rows],c,t)
a.set_title('Head   /   overlapping H–I pairs',loc='left',fontweight='bold',pad=12)
a.legend(loc='lower left',frameon=False,fontsize=8)
r=json.load(open('../stack/verified.json'))['rms']['guarantees']
for key,c,t in [('classes_guaranteed',gold,'Class'),('sites_guaranteed',teal,'Full state')]:
    series(b,[v['db'] for v in r],[100*v[key]/97 for v in r],c,t)
b.legend(loc='lower right',frameon=False,fontsize=8)
b.set_title('Stack   /   states guaranteed',loc='left',fontweight='bold',pad=12)
for ax in (a,b):style(ax)
a.set_xticks(range(40,71,5));b.set_xticks(range(40,61,5))
finish('contrast')
fig,a=plt.subplots(figsize=(8.1,2.55))
p=list(csv.DictReader(open('../engine/pairs.csv')))
for k,(loc,ml) in enumerate(product(['cortical','deep'],[10,20,30])):
    g=np.array([float(r['upper_1e-12'])*1e-12 for r in p if r['location']==loc and int(r['mL'])==ml]).reshape(-1,2)
    q=-20*np.log10(g.max(axis=1));col=teal if k<3 else gold
    a.plot([q.min(),q.max()],[k,k],linewidth=2,color=col)
    a.scatter(q,np.full(len(q),k),s=18,c=col,edgecolors='white',linewidths=.5,zorder=2)
    a.text(q.max()+.7,k,f'{q.min():.1f}–{q.max():.1f}',va='center',fontsize=8.5)
a.set_yticks(range(6),[f'{q}   {n} mL' for q,n in product(['Superficial','Deep'],[10,20,30])])
a.set_ylim(5.65,-.65);a.set_xlim(47,89);a.set_xticks(range(50,86,5))
a.axvspan(50,60,color='#e4edef',zorder=0);a.grid(axis='x',color=grid,linewidth=.5)
a.tick_params(length=0,pad=5);a.set_xlabel('Critical SNR for the better of two frequencies  (dB)')
finish('threshold')
fig,(a,b)=plt.subplots(1,2,figsize=(8.1,2.6),gridspec_kw={'wspace':.38})
x=np.array([0,1,2]);vals=[600.77,380.41,192.98]
a.bar(x,vals,width=.57,color=teal,zorder=2)
for t,v in enumerate(vals): a.text(t,v+15,f'{v:.0f}',ha='center',fontsize=9)
a.set_xticks(x,['1','4','16']);a.set_ylim(0,700);a.set_ylabel('Contact shift  (µV RMS)');a.set_xlabel('Independent groups per footprint')
p=list(csv.DictReader(open('../tiles/main/pairs.csv')))
for loc,c,lab in [('deep',gold,'Deep'),('cortical',teal,'Superficial')]:
    r=[v for v in p if int(v['groups_per_pad'])==16 and v['location']==loc and float(v['rho_ohm_m2'])>=.25]
    b.semilogx([float(v['max_series_burden_V']) for v in r],[float(v['witness_sufficient_dB']) for v in r],'o-',markersize=4,label=lab,color=c)
b.set_ylabel('Sufficient SNR threshold  (dB)');b.set_xlabel('Extra film drop  (V)');b.set_xticks([1,2,5,10,20],['1','2','5','10','20'])
b.axhline(60,color=ink,ls='--',lw=.8);b.legend(loc='center right',bbox_to_anchor=(1,.77),frameon=False,fontsize=8)
for ax in [a,b]:ax.grid(axis='y',color=grid,linewidth=.6);ax.tick_params(length=0,pad=4)
finish('tiles')
# Exact schematic of the cube union, with two possible vertical links marked.
fig,(a,b)=plt.subplots(1,2,figsize=(8,3.15),gridspec_kw={'wspace':.17})
ax=a
def pr(v):
    x,y,z=v
    return np.array([.85*x-.7*y,-.30*x-.37*y-.93*z])
for q in sorted(product(range(7),repeat=3),key=lambda t:t[0]+t[1]-t[2]):
    q=np.array(q)
    if (q%2).sum()>1:continue
    colors=['#9bbec2','#6797a0','#d8e9e6'] if sum(q%2)==0 else ['#446577','#254354','#7898a6']
    if tuple(q) in [(2,2,1),(2,2,3)]:colors=['#ce8238','#af5b21','#ecc27a']
    for i in range(3):
        u,v,w=np.eye(3)[[i,(i+1)%3,(i+2)%3]]
        t=q+(u if i<2 else 0)
        col=('#c7893d' if i==2 and q[2]==0 and sum(q%2)==0 else colors[i])
        ax.add_patch(Polygon([pr(r) for r in (t,t+v,t+v+w,t+w)],closed=True,facecolor=col,edgecolor='white',lw=.28))
a.autoscale();a.set_aspect('equal');a.axis('off')
for z in range(4):
    for x in range(4):
        b.add_patch(Polygon([[2*x,2*z],[2*x+1,2*z],[2*x+1,2*z+1],[2*x,2*z+1]],facecolor='#b6d5d4'))
        if z==0:b.plot([2*x,2*x+1],[0,0],linewidth=3,color=gold,solid_capstyle='butt')
        if x<3:b.fill_between([2*x+1,2*x+2],2*z,2*z+1,color=ink)
        if z<3:b.fill_between([2*x,2*x+1],2*z+1,2*z+2,color=gold if x==1 and z<2 else ink)
for y,lab in [(1.5,'54'),(3.5,'70')]:b.text(2.5,y,lab,ha='center',va='center',color='white',fontweight='bold',fontsize=8.5)
for z,g in enumerate([1,4,8,64]):b.text(7.35,2*z+.5,'g = '+str(g),va='center',color=muted)
b.axis('off');b.set_xlim(-.2,9.5);b.set_ylim(7.3,-.2);b.set_aspect('equal')
a.set_title('Finite 3D conductor',loc='center',fontweight='bold')
b.set_title('Section through the two rival vias',loc='center',fontweight='bold')
finish('solid')

# Contacts for the deep 10 mL finite-model witness, in numerical centers.
from matplotlib.colors import LinearSegmentedColormap
data=np.load('../collision/dyadic.npz')
g=data['G'][0].astype(float)
fig,axs=plt.subplots(1,2,figsize=(8,1.52))
fig.subplots_adjust(wspace=.26)
cmap=LinearSegmentedColormap.from_list('contact',[teal,'#f2f4f3',gold])
for fi,a in enumerate(axs):
    v=np.log2(g[1,fi]/g[0,fi])
    mesh=a.imshow(v,aspect='auto',cmap=cmap,vmin=-1,vmax=1,interpolation='nearest')
    a.set_title(['10 kHz','100 kHz'][fi],loc='left',fontsize=9,pad=5,fontweight='bold')
    a.set_xticks([0,4,9,14,19],['1','5','10','15','20'])
    a.set_yticks([0,4,9],['1','5','10'])
    a.set_xlabel('Pad',labelpad=0,fontsize=8);a.tick_params(length=0,labelsize=8,pad=2)
    a.set_ylabel('Drive',fontsize=8)
cb=fig.colorbar(mesh,ax=axs,pad=.05,aspect=10)
cb.set_ticks([-1,0,1],labels=['½×','1×','2×'])
cb.ax.tick_params(length=0,labelsize=8)
finish('admittance')
