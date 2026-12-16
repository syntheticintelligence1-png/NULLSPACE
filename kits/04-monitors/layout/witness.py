"""GDSII slices of the W/Si reference geometry in micrometres. No foundry PDK."""
import gdstk as gd
import os,csv
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
lib=gd.Library(name='W_SI_TEST_GEOMETRY',unit=1e-6,precision=1e-9)
cell=lib.new_cell('WITNESS_A')
def rect(l,x,y,w,h):
    cell.add(gd.rectangle((x,y),(x+w,y+h),layer=l))
rect(99,0,0,160,160)
with open('witness_sites.csv','w',newline='') as stream:
    w=csv.writer(stream)
    w.writerow(['site','x_um','y_um','state','width_A_um','width_B_um'])
    for j in range(64):
        i,r=j%8,j//8
        c=(i+3*r)%4
        x,y=10+20*i,10+20*r
        for l in [1,2,4,6,7]:rect(l,x-1,y-1,2,2)
        wa=.75 if c&1 else 2
        wb=.75 if c&2 else 2
        rect(3,x+1-wa,y-1,wa,2)
        rect(5,x-1,y-1,2,wb)
        w.writerow([j,x,y,['intact','a','b','ab'][c],wa,wb])
        for f in [10,20]:
            rect(f,x-1,y-1,.75,2)
            rect(f+1,x+.25,y-1,.75,2)
lib.write_gds('witness.gds')
loaded=gd.read_gds('witness.gds')
assert len(loaded.cells)==1 and abs(loaded.unit-1e-6)<1e-15
polys=loaded.cells[0].polygons
assert len(polys)==11*64+1
def boxes(l):
    return [p for p in polys if p.layer==l]
for g in (1,2,3,4,5,6,7,10,11,20,21):
    assert len(boxes(g))==64
    area=176 if g in [3,5] else 256 if g<10 else 96
    assert abs(sum(p.area() for p in boxes(g))-area)<1e-8
for f in [10,20]:
    assert not gd.boolean(boxes(f),boxes(f+1),'and')
    assert not gd.boolean(boxes(f)+boxes(f+1),boxes(1),'not')
print('PASS GDS round trip. 705 polygons. 64 addresses. XY extents 160 x 160 um. Geometry only.')
