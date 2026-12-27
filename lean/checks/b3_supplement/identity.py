#!/usr/bin/env python3
"""Compare the six literal operator expansions with the archived contraction.

No numeric evaluation in the exact pairing-class comparisons.
Copyright (C) Dave Goel 2026-now. All rights reserved.
See ../../../LICENSE and ../../../NOTICE.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
import argparse
import json
import hashlib
import pauli
import ordered
import residual
import five_physical as fp
import outer_replay
from rectangles import point,expand

ONE=residual.ONE
ALLOWED={ONE}|residual.SYMBOLS


def read_rows(path):
    with Path(path).open() as stream:
        for line in stream:
            yield json.loads(line)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def form():
    return [Counter() for _ in range(6)]


def angular(profile):
    # Expand T.w, T.b2 and T.b4 in the two ordered cosine orientations.
    matrices=outer_replay.spatial_terms(profile)
    table={}
    for idx,matrix in enumerate(matrices):
        order=2*idx
        for row,col in ordered.offsets(order):
            table[order,row,col]={ONE:matrix[row,col]}
        for row,col in zip(*matrix.nonzero()):
            assert (order,int(row),int(col)) in table
    return table


def target_prices(prices,order,row,col):
    if order%2==0:
        return prices[order,row,col]
    # Directly from the ordered sum at RegistryChallenge.lean 636.
    mult=(2 if row else 1)*(2 if col else 1)
    poly=Counter({(order,row,col):Q(mult)})
    poly[order,0,0]-=mult*(-1)**(row+col)
    return {symbol:num for symbol,num in poly.items() if num}


def target(path):
    profile=fp.load(Path.cwd(),"hat665_physical14",fp.HAT)
    prices=angular(profile)
    result=form()
    seen=set()
    counts=Counter()
    for order,row,col,terms,stats in read_rows(path):
        assert (order,row,col) not in seen
        seen.add((order,row,col))
        counts.update(stats)
        price=target_prices(prices,order,row,col)
        for degree,edges,num in terms:
            assert 0<=degree<=order
            shape=tuple(map(tuple,edges))
            for symbol,value in price.items():
                # Left and right factors contain 1/2 each and a factor 1/2 per bracket.
                result[degree][shape,symbol]-=Q(num,2**(order+2))*value
    assert seen=={(n,i,j) for n in range(6) for i,j in ordered.offsets(n)}
    assert len(seen)==321 and counts["seven"]>0 and counts["disjoint"]>0
    print("Ordered moments",len(seen),"products",counts["retained"]+counts["omitted"],
          "omitted",counts["omitted"],"seven-site",counts["seven"],"disjoint omitted",counts["disjoint"])
    return result


def site_energy(degree):
    neighbors=(((1,0),(0,1)),((1,1),(1,-1)))[degree]
    result=Counter()
    for pos in neighbors:
        for shape,count in expand((point(0,0)|point(*pos),)).items():
            result[shape]+=Q(count,4)
    return result


def dual(primitive,patches):
    result=form()
    for path,maximum in [(primitive,2),(patches,0)]:
        seen=set()
        for degree,edges,num,den in read_rows(path):
            shape=tuple(map(tuple,edges))
            assert 0<=degree<=maximum and (degree,shape) not in seen and den>0
            seen.add((degree,shape))
            result[degree][shape,ONE]+=Q(num,den)
        assert {d for d,_ in seen}==set(range(maximum+1))
    for offset,(name,pin) in enumerate([("compact_five",fp.PRIMARY),("slope12five",fp.SECOND["five"])]):
        record=fp.load(Path.cwd(),name,pin)
        mu=Q(int(record["mu"]),2**46)
        for deg,value in enumerate([Q("-0.6679209412"),Q("0.4061558609")]):
            result[offset+deg][(),ONE]+=mu*value
            for shape,coeff in site_energy(deg).items():
                result[offset+deg][shape,ONE]-=mu*coeff
    return result


def residual_form(path):
    result=form()
    seen=set()
    for degree,horizontal,vertical,terms in read_rows(path):
        xx,zz=int(horizontal,16),int(vertical,16)
        assert 0<=degree<6 and (xx|zz).bit_length()<=pauli.SIDE**2
        assert (degree,xx,zz) not in seen and (xx|zz).bit_count()<=6
        seen.add((degree,xx,zz))
        classes=pauli.split(xx,zz)
        for symbol,num,den in terms:
            assert tuple(symbol) in ALLOWED and num and den>0
            for shape in classes:
                result[degree][shape,tuple(symbol)]+=Q(num,den)
    print("Residual words by degree",sorted(Counter(d for d,_,_ in seen).items()))
    return result


def verify(degree,goal,operator,rho,verbose=True):
    combined=Counter(goal)
    combined.subtract(operator)
    combined.update(rho)
    failures=[(key,num) for key,num in combined.items() if num]
    if failures:
        raise ValueError(("nonzero pairing coefficient",degree,len(failures),failures[:2]))
    if verbose:
        classes={shape for shape,symbol in combined}
        assert classes and all(symbol in ALLOWED for shape,symbol in combined)
        print("PASS d =",degree,": exact targetCoeff - dualCoeff + rho = retained + omitted,",
              "retained <= 6 sites, omitted odd axis,",
              len(classes),"pairing classes,",len(combined),"class-symbol positions,",
              "nonzero normal-form coefficients = 0")


def perturb(degree,goal,operator,rho,key):
    wrong=rho.copy()
    wrong[key]+=Q(1,2**160)
    try:
        verify(degree,goal,operator,wrong,False)
    except ValueError:
        return
    raise AssertionError("altered residual accepted")


def run(paths):
    for path in paths:
        print("INPUT",path,digest(path))
    goals=target(paths[0])
    operators=dual(paths[1],paths[2])
    residuals=residual_form(paths[3])
    for degree,(goal,operator,rho) in enumerate(zip(goals,operators,residuals,strict=True)):
        verify(degree,goal,operator,rho)
        perturb(degree,goal,operator,rho,((),ONE))
        changed=next(key for key,num in goal.items() if num and key[1]!=ONE and key[1][1:]!=(0,0))
        perturb(degree,goal,operator,rho,changed)
    print("PASS 12 negative controls, constant and nonconstant price errors of 2^-160 rejected")
    print("PASS identity_normalForm for d=0..5 with the same exact residuals as the charge input")


def test():
    assert target_prices({},1,0,0)=={}
    assert target_prices({},5,1,2)=={(5,1,2):4,(5,0,0):4}
    assert site_energy(0)=={((0,1),):Q(3,2)}
    key=((),(3,1,2))
    goal=Counter({key:Q(-1,3)})
    rho=Counter({key:Q(1,3)})
    verify(0,goal,{},rho,False)
    perturb(0,goal,{},rho,key)
    perturb(0,goal,{},rho,((),(3,2,1)))
    print("PASS signs, ordered orientations, energy and tiny-error controls")


if __name__=="__main__":
    assert __debug__
    parser=argparse.ArgumentParser()
    task=parser.add_mutually_exclusive_group(required=True)
    task.add_argument("--test",action="store_true")
    task.add_argument("--rows",nargs=4)
    args=parser.parse_args()
    test() if args.test else run(args.rows)
