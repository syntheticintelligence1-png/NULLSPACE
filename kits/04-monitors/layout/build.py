"""Generate STEP, DXF, cut and probe data. All coordinates in mm."""
from pathlib import Path
import csv,json,os
import cadquery as cq
import ezdxf
from ezdxf import units
from collections import Counter
os.chdir(Path(__file__).resolve().parent)
N=8
XY=[(7+6*(j%8),7+6*(j//8)) for j in range(64)]
posts=[(3,3),(3,53),(53,53),(53,3)]
edges=[(0,0),(56,0),(56,56),(2,56),(0,54)]
def rect(x,y,w,h):
    return [(x-w/2,y-h/2),(x+w/2,y-h/2),(x+w/2,y+h/2),(x-w/2,y+h/2)]
def dxf(name,plate):
    doc=ezdxf.new('R2010');doc.units=units.MM
    m=doc.modelspace()
    for l,c in [('PROFILE',7),('THROUGH',1),('FORCE',2),('SENSE',4),('LAND_MAX',8)]:
        doc.layers.add(l,color=c)
    def line(l,p):m.add_lwpolyline(p,close=True,dxfattribs={'layer':l})
    if plate:
        line('PROFILE',edges)
        for pt in posts:m.add_circle(pt,1.7,dxfattribs={'layer':'THROUGH'})
    for x,y in XY:
        if plate:line('THROUGH',rect(x,y,2.06,2.06))
        else:
            for tag,dx in [('FORCE',-.625),('SENSE',.625)]:
                line('LAND_MAX',rect(x+dx,y,.75,2))
                line(tag,rect(x+dx,y,.5,1.5))
    doc.saveas(name+'.dxf')
    d=ezdxf.readfile(name+'.dxf')
    assert not d.audit().has_errors
    assert len(d.modelspace())==(69 if plate else 256)
dxf('guide',True);dxf('probe_world',False)
# Machining nominal. Broach or precision-cut the square holes within drawing limits.
guide=cq.Workplane('XY').polyline(edges).close().extrude(4)
guide=guide.cut(cq.Workplane('XY').pushPoints(XY).rect(2.06,2.06).extrude(4))
guide=guide.cut(cq.Workplane('XY').pushPoints(posts).circle(1.7).extrude(4))
assert guide.val().isValid()
cq.exporters.export(guide,'guide.step')
assert abs(cq.importers.importStep('guide.step').val().Volume()-guide.val().Volume())<1e-6

def table(file,fields,rows):
    with open(file+'.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow(fields);w.writerows(rows)
def metal(j):
    # reference array in normal mode, optional blind swaps in challenge mode.
    return ['Cu','CuNi10','430' if j&1 else 'CuNi10','CuNi10',
            'NiCr40' if j&2 else 'CuNi10','CuNi10','Cu']
def parts(state):
    z=0.
    res=[]
    for r,(grade,length) in enumerate(zip(state,[2,9.9535,7.969,7.969,7.969,9.9535,2])):
        if r:
            for g,v in [('Ni',.003),('SAC305',.025),('Ni',.003)]:
                res.append((g,z,v));z=round(z+v,6)
        res.append((grade,z,length));z=round(z+length,6)
    assert z==48.0
    return res
def cube(g,z,h):return cq.Solid.makeBox(2,2,h,(-1,-1,z))
P={};cut=[];bom=Counter()
for j in range(4):
    a=parts(metal(j))
    P[j]=cq.Compound.makeCompound([cube(*p) for p in a])
    cq.exporters.export(P[j],f'rail_{j}.step')
    q=cq.importers.importStep(f'rail_{j}.step')
    assert len(q.solids().vals())==25 and abs(sum(i.Volume() for i in q.solids().vals())-192)<1e-7
    for s,(g,z,l) in enumerate(a):
        cut.append([j,s,g,z,round(z+l,6),l])
        bom[g,l]+=16
table('cut',['code','part','material','z0','z1','length_mm'],cut)
table('metal_counts',['grade','thickness_mm','pieces_or_films'],[[g,l,n] for (g,l),n in bom.items()])
def code(j):return ((j%8)+3*(j//8))%4
assert sorted(Counter(map(code,range(64))).values())==[16]*4
stack=[guide.val().translate((0,0,z)) for z in [3,41]]
# The rack model combines each joint into one 31 um solid to reduce file size.
pins=[];sample=[];guards=[]
for j,(x,y) in enumerate(XY):
    c=code(j);v=metal(c)
    for s,(g,z,l) in enumerate(parts(v)):
        if s%4==0: stack.append(cube(g,z,l).translate((x,y,0)))
        if s%4==1: stack.append(cube('joint',z,.031).translate((x,y,0)))
    for end in (0,48):
        for t,dx in [('F',-.625),('S',.625)]:
            pins.append([j,x,y,end,t,x+dx,y,4*j+2*(end>0)+(t=='S')])
    sample.append([j,j%8,j//8,x,y,c,v[2],v[4]])
    guards.append([j]+[(j>>b)&1 for b in range(6)])
table('pins',['rail','cx','cy','end_z','net','pin_x','pin_y','pin_id'],pins)
table('placement',['rail','i','j','cx','cy','code','slot_A','slot_B'],sample)
table('guard',['rail']+['phase_'+str(b) for b in range(6)],guards)
cq.exporters.export(cq.Compound.makeCompound(stack),'rack_8x8.step')
rr=cq.importers.importStep('rack_8x8.step').solids().vals()
assert len(rr)==834 and abs(sum(s.Volume() for s in rr)-2*guide.val().Volume()-64*192)<1e-4
print('PASS 4 rail STEP, rack with',len(rr),'solids, guide STEP and two DXFs. Counts',bom)
