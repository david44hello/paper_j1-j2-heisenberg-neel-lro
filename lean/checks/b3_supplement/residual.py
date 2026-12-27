#!/usr/bin/env python3
"""Construct real residuals using rational linear forms in ordered price integrals.

Divide the parity constant as a rational and test all 56 orientations for exact arithmetic.
Copyright (C) Dave Goel 2026-now. All rights reserved.
See ../../../LICENSE and ../../../NOTICE.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import sys
import json
import numpy as np
from flint import arb,arb_mat,ctx
from reciprocal import normalized_hat
import five_physical as fp
import five_cold_boxes as boxes
import outer_replay
import pauli

ONE=(-1,0,0)
ODD=(1,3,5)
SYMBOLS={(order,row,col) for order in ODD for row in range(order+1) for col in range(order+1)}
IDENTITY=(0,0)


def shifted(order,row,col):
    # RegistryChallenge.lean 610–612, subtract the signed constant even at (0,0).
    coefficients=Counter({(order,row,col):Q(1)})
    coefficients[order,0,0]-=(-1)**(row+col)
    return {key:num for key,num in coefficients.items() if num}


def folded(order,row,col):
    # The stored orbit uses the average. Relate it to the ordered symbols explicitly.
    result=Counter()
    for first,second in ((row,col),(col,row)):
        for key,num in shifted(order,first,second).items():
            result[key]+=Q(num,2)
    return result


@lru_cache(maxsize=50000)
def masks(data):
    xx=zz=0
    for row,col,parity,color in np.frombuffer(data,dtype=np.int16).reshape(8,4).tolist():
        if color==-1:
            assert (row,col,parity)==(-1,-1,-1)
            continue
        assert color in (1,2,3) and parity==(row+col)%2
        assert -20<=row<=21 and -20<=col<=21
        bit=1<<(pauli.CENTER+pauli.SIDE*row+col)
        assert not (xx|zz)&bit
        if color&1:
            xx|=bit
        if color&2:
            zz|=bit
    assert (xx|zz).bit_count()<=6
    return xx,zz


def spectral(profile,layers):
    words,rows=fp.path_cold.entries()
    assert len(fp.path_cold.domain(rows))==197 and len(rows)==175
    prices={tuple(key[1:]):Q(num,fp.S) for key,num in
            zip(profile["keys"].tolist(),profile["prices"].tolist(),strict=True) if key[0]!=-1}
    for key,terms in rows.items():
        form=folded(*key) if key[0]%2 else {ONE:prices[key]}
        for index,poly in terms.items():
            word=masks(words[index].tobytes())
            for degree,value in enumerate(poly):
                if value:
                    for symbol,num in form.items():
                        layers[degree][word][symbol]+=value*num


def smooth(model,extra,record,layers,offset):
    gram,station,mu=fp.additional(model,record)
    labels=[masks(row.tobytes()) for row in extra["words"]]
    assert np.array_equal(extra["words"][:8242],model["moments"]) and labels[0]==IDENTITY
    for name,start,weights in [("energy",0,gram),("stationarity",len(gram)+int(model["n_ge"]),station)]:
        for idx,weight in enumerate(weights,start):
            if weight:
                for col,value in fp.rawrow(model,idx):
                    assert 0<=col<8242
                    layers[offset][labels[col]][ONE]+=weight*value
        for idx,col,num,den in extra[name].tolist():
            assert 0<=idx<len(weights) and 0<=col<len(labels) and den>0
            layers[offset+1][labels[col]][ONE]+=weights[idx]*Q(num,den)
    for degree,endpoint in enumerate(fp.ROTATED):
        layers[offset+degree][IDENTITY][ONE]+=endpoint*mu
        layers[offset+degree][labels[1+degree]][ONE]-=Q(3,2)*mu
    return mu


def patches(model,record,layer):
    labels=[masks(raw) for raw in fp.physical_labels(model)]
    assert labels[0]==IDENTITY
    prices=fp.cut.tested()
    for tag,tick in zip(fp.TAGS, record["cuts"].tolist(), strict=True):
        assert tick>=0
        for index,num in prices[tag].items():
            layer[labels[index]][ONE]+=Q(tick,fp.UNIT)*num
    ticks=iter(record["ticks"].tolist())
    for block,shift in zip(fp.patch.dictionary(),(54169,36753,61911),strict=True):
        layer[IDENTITY][ONE]-=Q(shift,4*fp.patch.SCALE)
        for terms in block[3]:
            price=Q(next(ticks),fp.patch.SCALE)
            for index,num in terms.items():
                layer[labels[index]][ONE]+=price*num
    assert next(ticks,None) is None


def construct(profile):
    layers=[defaultdict(Counter) for _ in range(6)]
    model=fp.load(Path.cwd(),"E10six",fp.MODEL)
    extra=fp.load(Path.cwd(),"energy_slopes",fp.SLOPES)
    primary=fp.load(Path.cwd(),"compact_five",fp.PRIMARY)
    secondary=fp.load(Path.cwd(),"slope12five",fp.SECOND["five"])
    spectral(profile,layers)
    first=smooth(model,extra,primary,layers,0)
    patches(model,primary,layers[0])
    second=smooth(model,extra,secondary,layers,1)
    assert 0<=first<Q("1.615") and 0<=second<Q("4.962")
    print("multipliers",first,second)
    return layers


def integrals(profile):
    # No symmetry assumption on a diagonal tile. The other half of an
    # off-diagonal tile is the transpose. The cubic hats each integrate to 1/4.
    table=fp.load(Path.cwd(),"hat665_cx8",boxes.TRIALS[8])
    assert str(table["profile"])==fp.HAT and int(table["pieces"])==8
    axis=outer_replay.grid([Q(val,fp.S) for val in profile["nodes"].tolist()],8)
    spans=list(zip(axis,axis[1:]))
    assert len(spans)==192
    basis=[arb_mat([normalized_hat(lo,hi,freq) for freq in range(6)]) for lo,hi in spans]
    pairs=[(ii,jj) for ii in range(192) for jj in range(ii,192) if spans[jj][0]>=fp.HOLE]
    assert len(pairs)==18492 and np.array_equal(table["pairs"],pairs)
    total={order:arb_mat(6,6) for order in ODD}
    area=Q(0)
    for (ii,jj),block in zip(pairs,table["prices"].reshape(-1,4,4,4),strict=True):
        size=(axis[ii+1]-axis[ii])*(axis[jj+1]-axis[jj])
        area+=size*(1+(ii!=jj))
        for index,order in enumerate(ODD,1):
            raw=arb_mat([[fp.ball(Q(val)) for val in row] for row in block[:,:,index].tolist()])
            piece=basis[ii]*raw*basis[jj].transpose()*fp.ball(size/16)
            total[order]+=piece
            if ii!=jj:
                total[order]+=piece.transpose()
    assert area==1-fp.HOLE**2
    values={(order,ii,jj):total[order][ii,jj] for order,ii,jj in SYMBOLS}
    assert len(values)==56 and all(val.is_finite() for val in values.values())
    print("PASS ordered integrals",len(values),"boxes",len(pairs),"640-bit Arb, area",area)
    values[ONE]=arb(1)
    return values


def charges(layers,profile):
    ctx.prec=640
    values=integrals(profile)
    limits=list(map(Q,["2.196078","28.792174","5.447308","1.384304","0.134373"]))
    for degree,layer in enumerate(layers):
        total=arb(0)
        for word,poly in layer.items():
            value=sum((fp.ball(coeff)*values[var] for var,coeff in poly.items() if coeff),arb(0))
            total+=value if word==IDENTITY else abs(value)
        limit=limits[degree-1] if degree else -Q(".018905342")-Q(".0001242716")
        assert total<fp.ball(limit),(degree,total,limit)
        print("PASS degree",degree,"charge",total.str(26),"upper below",limit)


def save(filename,layers):
    with Path(filename).open("x") as output:
        for degree,layer in enumerate(layers):
            for (xx,zz),terms in sorted(layer.items()):
                assert all(isinstance(num,(int,Q)) for num in terms.values())
                poly=[[var,num.numerator,num.denominator] for var,num in sorted(terms.items()) if num]
                if poly:
                    print(json.dumps([degree,hex(xx),hex(zz),poly],separators=(",",":")),file=output)


def main():
    assert __debug__
    if sys.argv[1:]==["--test"]:
        assert not shifted(1,0,0)
        assert all(isinstance(value,Q) for key in SYMBOLS for value in folded(*key).values())
        assert folded(3,1,0)=={(3,1,0):Q(1,2),(3,0,1):Q(1,2),(3,0,0):1}
        assert shifted(3,1,1)=={(3,1,1):1,(3,0,0):-1}
        assert masks(fp.IDENTITY)==IDENTITY
        print("PASS symbol, parity and identity controls")
        return
    assert len(sys.argv)==3 and sys.argv[1]=="--out"
    profile=fp.load(Path.cwd(),"hat665_physical14",fp.HAT)
    layers=construct(profile)
    save(sys.argv[2],layers)
    charges(layers,profile)


if __name__=="__main__":
    main()
