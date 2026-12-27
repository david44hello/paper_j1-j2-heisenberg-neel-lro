#!/usr/bin/env python3
"""Construct literal rectangle contributions from the patch operator inputs.

Include every placement, signed correction, and actual shift.
Copyright (C) Dave Goel 2026-now. All rights reserved.
See ../../../LICENSE and ../../../NOTICE.
"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import numpy as np
import pauli
import five_physical as fp
import suffix_ritz as cut


def point(xx,yy):
    assert -20<=xx<=21 and -20<=yy<=21
    return 1<<(pauli.CENTER+pauli.SIDE*xx+yy)


@lru_cache(maxsize=40000)
def expand(masks):
    assert len(masks)<=3
    assert all(pair.bit_count()==2 for pair in masks) and sum(masks).bit_count()==2*len(masks)
    form=Counter()
    for colors in product((1,2,3),repeat=len(masks)):
        xx=sum(edge for color,edge in zip(colors,masks) if color&1)
        zz=sum(edge for color,edge in zip(colors,masks) if color&2)
        form.update(pauli.split(xx,zz))
    return form


def add(form,terms,weight):
    for shape,num in terms.items():
        form[shape]+=num*weight


def maps(width,height,square):
    # Same four mirrors as overlap_exact.local_operator. Include both rotations
    # of each rectangle on the large square. No additional rotation on a small patch.
    for flipx,flipy in product((False,True),repeat=2):
        mirrored=[(width-1-xx if flipx else xx, height-1-yy if flipy else yy)
                  for xx in range(width) for yy in range(height)]
        if not square:
            yield [point(xx,yy) for xx,yy in mirrored]
            continue
        for swap in (False,True):
            rows,cols=(height,width) if swap else (width,height)
            for dx,dy in product(range(5-rows),range(5-cols)):
                yield [point(dx+(yy if swap else xx),dy+(xx if swap else yy)) for xx,yy in mirrored]


def project(terms,sites):
    assert len(set(sites))==len(sites)
    result=Counter()
    for pairs,value in terms:
        assert all(0<=end<len(sites) for pair in pairs for end in pair)
        masks=tuple(sorted(sites[first]|sites[second] for first,second in pairs))
        add(result,expand(masks),value)
    return result


def average(form,width,height,terms,scale,square):
    images=list(maps(width,height,square))
    assert images and len(images)==({(3,4):16,(2,4):24,(3,3):32}[width,height] if square else 4)
    combined=Counter()
    for sites in images:
        combined.update(project(terms,sites))
    add(form,combined,Q(1,len(images)*scale))


def large(tag):
    data=json.loads(Path(tag+".json").read_bytes())
    square=[point(*divmod(pos,4)) for pos in range(16)]
    form=Counter()
    scale=data["scale"]
    if tag in cut.BRUTE:
        width,height,_,threshold=cut.BRUTE[tag]
        if width==3:
            average(form,width,height,data["terms"],scale,True)
        else:
            add(form,project(data["terms"],square),Q(1,scale))
        form[()]-=threshold
        return form
    base,_,_,num,threshold=cut.BASIS[tag]
    assert data["energy_numerator"]==num and scale==2**40
    layers=json.loads(Path(base+".json").read_bytes())
    assert [(ww,hh) for ww,hh,_ in layers]==[(3,4),(2,4),(3,3),(2,5)]
    for width,height,terms in layers[:3]:
        average(form,width,height,terms,scale,True)
    # Includes each signed zero-sum exchange correction.
    add(form,project(data["terms"],square),Q(1,scale))
    edges=[(pos,pos+delta) for pos in range(16) for delta in (1,4)
           if (pos%4<3 if delta==1 else pos<12)]
    assert len(edges)==24
    add(form,project([([edge],num) for edge in edges],square),Q(1,48*scale))
    form[()]-=Q(threshold)+Q(num,scale)*cut.U
    return form


def small(form,record):
    ticks=iter(record["ticks"].tolist())
    for (width,height,pairs,_),shift in zip(fp.patch.dictionary(),[54169,36753,61911],strict=True):
        terms=[(pairing,next(ticks)) for pairing in pairs]
        average(form,width,height,terms,2**52,False)
        form[()]-=Q(shift,2**54)
        print("rectangle",width,height,len(terms),"terms before symmetrizing")
    assert next(ticks,None) is None


def aggregate():
    record=fp.load(Path.cwd(),"compact_five",fp.PRIMARY)
    form=Counter()
    for tag,tick in zip(fp.TAGS,record["cuts"].tolist(),strict=True):
        assert tick>=0 and fp.UNIT==2**46
        part=large(tag)
        print("cut",tag,"classes",sum(bool(num) for num in part.values()),"weight",Q(tick,2**46))
        add(form,part,Q(tick,2**46))
    small(form,record)
    return form


def test():
    assert expand(())=={():1}
    assert expand((point(0,0)|point(0,1),))=={((0,1),):3}
    assert len(list(maps(2,5,True)))==0
    try:
        expand((3,6))
    except AssertionError:
        print("PASS identity, bond, placement and shared endpoint controls")
        return
    raise AssertionError("overlapping pairs accepted")


if __name__=="__main__":
    assert __debug__
    if sys.argv[1:]==["--test"]:
        test()
    else:
        assert len(sys.argv)==3 and sys.argv[1]=="--out"
        form=aggregate()
        with Path(sys.argv[2]).open("x") as stream:
            for shape,num in sorted(form.items()):
                if num:
                    print(json.dumps([0,shape,num.numerator,num.denominator]),file=stream)
        print("PASS literal A0 through A3 expansion in the pairing classes")
