"""Build two PDF figures using the saved lab outputs, NumPy and Matplotlib.
Run with charts.py next to lab2/, or inside manuscript/ beside ../lab2/.
The disk layouts come directly from the experimental seeds in lab2/invert.py.
"""
from pathlib import Path
import sys
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from matplotlib.ticker import FixedLocator
here=Path(__file__).resolve().parent
lab=(here if (here/'lab2').is_dir() else here.parent)/'lab2'
sys.path.insert(0,str(lab))
from invert import experiment
ink='#132d42'
teal='#006d70'
rust='#ac4a23'
slate='#516d83'
plt.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','text.color':ink,
                     'axes.labelcolor':ink,'axes.titlecolor':ink,'pdf.fonttype':42,
                     'xtick.color':slate,'ytick.color':slate,'axes.spines.right':False,
                     'axes.spines.top':False,'axes.spines.left':False,'axes.spines.bottom':False})
sites,D=experiment()
fig,axs=plt.subplots(1,2,figsize=(6.55,2.05))
fig.subplots_adjust(left=0.02,right=.76,bottom=.01,top=.83,wspace=.07)
for k,ax in enumerate(axs):
    ax.set_aspect('equal')
    ax.set_xlim(-.73,.73)
    ax.set_ylim(-.58,.58)
    ax.set_title('Current pattern '+str(k+1),weight='bold',fontsize=10,pad=3)
    for (x,y),cur in zip(sites,D[:,k]):
        col=teal if cur>0 else rust if cur<0 else '#ffffff'
        ax.add_patch(Circle((x,y),.07,color=col,ec=col if cur else '#71899a',lw=1.1))
        if cur:ax.text(x,y,'+' if cur>0 else '−',color='white',ha='center',va='center',weight='bold',fontsize=9.5)
    ax.axis('off')
for y,t,c,label in ((.64,'+',teal,'+0.1 current'),(.46,'−',rust,'−0.1 current'),(.28,'','white','Passive')):
    fig.text(.786,y,t,ha='center',va='center',weight='bold',fontsize=9,color='white',
        bbox=dict(boxstyle='circle,pad=.15',fc=c,ec=c if t else '#71899a',lw=1.1))
    fig.text(.817,y,label,ha='left',va='center',fontsize=9)
fig.savefig(here/'patterns.pdf',metadata={'CreationDate':None})
plt.close()
def col(file,index,count=14):
    return np.array([float(line.split()[index]) for line in (lab/file).read_text().splitlines() if line.startswith('0.')][:count]).reshape(2,7)
fixed=col('oracle.txt',1)
homog=col('oracle.txt',2)
adjust=col('adaptive.txt',3)
fig,axs=plt.subplots(1,2,figsize=(7.1,3.36),sharey=True)
fig.subplots_adjust(left=.115,right=.985,bottom=.275,top=.84,wspace=.11)
for k,ax in enumerate(axs):
    ax.set_title(['A   Fixed contact scale','B   Contact scale proportional to h'][k],
                 loc='left',fontsize=9.6,weight='bold',pad=8)
    ax.set_yscale('log')
    ax.set_ylim(1.e-21,1.6e-5)
    ax.set_xlim(-.14,6.14)
    ax.yaxis.set_major_locator(FixedLocator([1e-6,1e-9,1e-12,1e-15,1e-18,1e-21]))
    ax.tick_params(which='both',length=0,pad=5,labelsize=8.8)
    ax.yaxis.grid(True,lw=.6,color='#d2dfe5')
    ax.set_axisbelow(True)
    ax.set_xlabel('Number of radius halvings',fontsize=9)
    for values,name,marker,color,style in [(fixed,'Fixed current','o',slate,'--'),
               (homog,'Homogeneous model','s',rust,'-.'),(adjust,'Pilot estimate','D',teal,'-')]:
        ax.plot(range(7),values[k],marker=marker,ms=4.3,lw=1.7,label=name,c=color,ls=style)
axs[0].set_ylabel('Absolute voltage change',fontsize=9)
fig.legend(*axs[0].get_legend_handles_labels(),loc='lower center',frameon=False,ncol=3,fontsize=9)
fig.savefig(here/'feedback.pdf',metadata={'CreationDate':None})
