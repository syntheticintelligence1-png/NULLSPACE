"""Rebuild manuscript diagrams. Invoke from the paper directory."""
import matplotlib
matplotlib.use("Agg")
import numpy as np
import matplotlib.pyplot as plt
from matplotlib import ticker
import csv, json
from pathlib import Path
plt.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':9})
ink='#152f40';shade='#516775';teal='#007b70';red='#c34226';gold='#a47514';blue='#426aa4';lgray='#ccd8dc'
root=Path('../experiments/optimal') if Path('../experiments/optimal').exists() else Path('optimal')
data=json.loads((root/'n20'/'results.json').read_text())
fig,axs=plt.subplots(1,2,figsize=(7.1,3.15))
for ax,k in zip(axs,[3,4]):
    obs=data[f'optimal_{k}']['best']
    ax.set_aspect('equal')
    for i in range(20):
        ax.plot([0,19],[i,i],lw=.52,color=lgray)
        ax.plot([i,i],[0,19],lw=.52,color=lgray)
    for i,(a,b) in enumerate(obs['pairs']):
        c=[ink,teal,blue,gold][i]
        for j in a,b:
            ax.scatter(j%20,j//20,s=125,fc=c,ec='white',lw=.75,zorder=5)
            ax.text(j%20,j//20,str(i+1),color='white',ha='center',va='center',fontsize=7.5,weight='bold',zorder=6)
    for a,b in obs['limiting_edges']:
        ax.plot([a%20,b%20],[a//20,b//20],lw=2.9,color=red,zorder=4)
    ax.set_xlim(-1.05,20.05);ax.set_ylim(20.05,-1.05)
    ax.set_title(f'{k} readings    /    {obs["half_gap_microohm"]:.3f} μΩ',color=ink,weight='bold',fontsize=10,loc='left',pad=8)
    ax.axis('off')
fig.subplots_adjust(left=.014,right=.986,top=.87,bottom=.01,wspace=.16)
fig.savefig('layouts.pdf')
plt.close()
r=list(csv.DictReader((root/'benchmarks.csv').open()))
x=[int(d['n']) for d in r]
fig,ax=plt.subplots(figsize=(7.05,2.65))
for label,key,col in [('Best four','optimal_4_uohm',teal),('Best three','optimal_3_uohm',ink),('Original three','guide_3_uohm',red)]:
    y=[float(d[key]) for d in r]
    ax.semilogy(x,y,linewidth=1.65,marker='o',ms=3.1,color=col)
    ax.text(20.55,y[-1],label,color=col,va='center',fontsize=8.5,fontweight='bold')
ax.set_xlim(2.9,25);ax.set_ylim(.05,3.7e5)
ax.set_xticks([3,5,8,10,12,15,17,20])
ax.set_yticks([.1,1,10,100,1000,10000,100000],labels=['0.1','1','10','100','1,000','10,000','100,000'])
ax.grid(axis='y',lw=.6,color=lgray)
ax.set_xlabel('Vertices per side',color=shade)
ax.tick_params(colors=shade,length=0,pad=5,labelsize=8)
ax.spines[:].set_visible(False)
fig.subplots_adjust(left=.112,right=.984,top=.98,bottom=.19)
fig.savefig('margins.pdf')
plt.close()
