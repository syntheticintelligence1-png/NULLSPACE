"""Reassemble body 0 of the adjacent phantom experiment for controlled comparisons."""
from pathlib import Path
import sys, time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'truth'))
import head as h
import numpy as np

def build(n=18,radial=2,body=0):
    h.START=time.monotonic()
    data=h.mesh(body,n,radial)
    xyz,tri,cells,region,vol,_,stats=data
    q,_=h.pads(body)
    ct=h.contacts(xyz,tri,q)
    lesions=h.lesion_data(xyz,cells,region,vol)
    result={}
    for f in [0,1]:
        for (label,loc,ml,_),S in h.lesion_schurs(data,ct,lesions,f):
            result[f,label,loc,ml]=S
    return ct,result
