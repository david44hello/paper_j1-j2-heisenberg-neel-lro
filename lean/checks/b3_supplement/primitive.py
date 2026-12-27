#!/usr/bin/env python3
"""Exact dual without the patches and scalar energy term.

Count both branches of every product in the exact support check.
Copyright (C) Dave Goel 2026-now. All rights reserved.
See ../../../LICENSE and ../../../NOTICE.
"""
import json
import five_physical as fp
from pathlib import Path
from collections import Counter
from functools import lru_cache
from math import isqrt
from fractions import Fraction as Q
from pathlib import Path
import sys
import numpy as np
import primitive_spin as spin
from pauli import multiply, bits, bonds, normal, decode, CENTER, SIDE

def divisor(terms):
    value=sum(int(n)**2 for _,_,n in terms)
    assert value>0
    return isqrt(value-1)+1

def step(terms,diagonal):
    # Real monomial X^x Z^z equals i^(-#Y) P. Compute twice the commutator.
    result=Counter()
    for xx,zz,price in terms:
        for edge,layer in bonds(xx|zz):
            if layer!=diagonal:
                continue
            for op in ((edge,0),(edge,edge),(0,edge)):
                (horiz,vert),phase=multiply(op,(xx,zz))
                if phase%2:
                    real=(phase-(xx&zz).bit_count()+(horiz&vert).bit_count())%4
                    assert real in (0,2)
                    result[horiz,vert]+=(1-real)*price
    return [(aa,bb,num) for (aa,bb),num in result.items() if num]

@lru_cache(maxsize=440000)
def project(xx,zz):
    size=(xx|zz).bit_count()
    assert size<=7
    ny=(xx&zz).bit_count()
    # Each product carries the exact phase i^(-ny). Omitted terms have odd axis count.
    axes = (xx.bit_count()-ny,ny,zz.bit_count()-ny)
    assert sum(axes)==size
    if any(axis%2 for axis in axes):
        return ()
    assert size<=6
    return tuple((key,1-ny%4) for key in normal(xx,zz))

def resolve(left,right,transpose=True):
    # Real factors. The left factor of each O^* [H,O] is adjointed first.
    sums=Counter()
    omitted=0
    retained=0
    for xx,zz,num in left:
        sign=-1 if transpose and (xx&zz).bit_count()%2 else 1
        for uu,vv,amount in right:
            labels=project(xx^uu,zz^vv)
            value=num*amount*sign*(-1 if (zz&uu).bit_count()%2 else 1)
            if labels:
                retained+=1
                for key,unit in labels:
                    sums[key]+=unit*value
            else:
                omitted+=1
    assert retained+omitted==len(left)*len(right)
    COUNTS["omitted"]+=omitted
    COUNTS["retained"]+=retained
    return {key:value for key,value in sums.items() if value}

COUNTS=Counter()

class Check(spin.Test):
    def __init__(self):
        super().__init__()
        assert list(self.data["shape"])==list(self.data["mirror_spec"])==[10,3,2,0,-1]
        with np.load("energy_slopes.npz",allow_pickle=False) as file:
            self.labels=[decode(row) for row in file['words'].tolist()]
        assert len(self.labels)==12366 and self.labels[0]==((),)
        self.weights=[fp.additional(self.data,fp.load(Path.cwd(),name,pin))
                      for name,pin in [("compact_five",fp.PRIMARY),("slope12five",fp.SECOND["five"])]]
        self.form=[Counter() for _ in range(3)]
        self.stations={}

    @lru_cache(maxsize=130000)
    def packed(self,mask):
        result=0
        for bit in bits(mask):
            row,col=self.sites[bit]
            assert -20<=row<=21 and -20<=col<=21
            result|=1<<(CENTER+SIDE*row+col)
        return result

    def vector(self,terms,left=False):
        result=[]
        for xx,zz,num in terms:
            for bit in bits(xx|zz):
                row,col=self.sites[bit]
                assert -19<=row<=20 and -19<=col<=20
                if left: assert row<=0
            assert (xx|zz).bit_count()<=3
            result.append((self.packed(xx),self.packed(zz),int(num)))
        return result

    def compare(self,expected,scale,affine=False):
        # Check every literal row against the archive, but accumulate the literal side.
        super().compare(expected,scale,affine)
        for offset,(gram,station,mu) in enumerate(self.weights):
            multiplier=gram[self.offset]/scale
            if multiplier:
                for shape,num in expected.items():
                    self.form[offset+int(affine)][shape]+=multiplier*num

    def contract(self,left,right,transpose=True):
        # Called for M and R by primitive_spin.Test. Recover both seed columns in R.
        first=self.vector(left,not transpose)
        second=self.vector(right)
        forward=resolve(first,second,transpose)
        if transpose:
            back=resolve(second,first)
        else:
            mirror=lambda bit: 1 << (CENTER+(1-self.sites[bit][0])*SIDE+self.sites[bit][1])
            def flip(column):
                return [(sum(mirror(bit) for bit in bits(xx)),sum(mirror(bit) for bit in bits(zz)),
                         num*(-1)**(xx.bit_count()+zz.bit_count())) for xx,zz,num in column]
            back=resolve(flip(right),self.vector(self.mirror(left,"bond")),False)
        assert back==forward
        return forward

    def energy(self,columns,label):
        first=self.offset
        ops=[self.vector(col.vector) for col in columns]
        derivatives=[[step(op,slope) for op in ops] for slope in (0,1)]
        for ii,jj in spin.upper(range(len(ops)),2):
            present=bool(columns[ii].sites and columns[jj].sites)
            skew=[]
            for degree,actions in enumerate(derivatives):
                ab=resolve(ops[ii],actions[jj])
                ba=resolve(ops[jj],actions[ii]) if ii!=jj else ab
                total=Counter(ab)
                total.update(ba)
                # Twice [H,U^t V] = U^t (2[H,V]) - (2[H,U])^t V.
                diff=Counter(ab)
                diff.subtract(resolve(actions[ii],ops[jj]))
                skew.append(spin.zeroes(diff))
                if present:
                    self.compare(spin.zeroes(total),4*divisor(ops[ii])*divisor(ops[jj]),bool(degree))
            key=spin.normalized(*skew)
            self.claims.add(key)
            self.stations.setdefault(key,(label,ii,jj,skew))
            self.offset+=int(present)
        self.end(label,sum(bool(col.sites) for col in columns),first)

    def ordinary(self):
        super().ordinary()
        count=int(self.data["n_eq"])
        first=len(self.data["indptr"])-1-count
        for idx in range(count):
            wanted=[self.resolve(spin.rawrow(self.data,first+idx)),self.resolve(self.station[idx])]
            key=spin.normalized(*wanted)
            if not key:
                assert not any(wanted)
                continue
            label,ii,jj,skew=self.stations[key]
            (power,shape),_=key[0]
            ratio=Q(wanted[power][shape],skew[power][shape])
            for degree,terms in enumerate(skew):
                assert {name:num*ratio for name,num in terms.items()}==wanted[degree]
                for offset,(_,station,_) in enumerate(self.weights):
                    # S includes 2 * ratio * station[idx] times U^t V.
                    mult=ratio*station[idx]
                    if mult:
                        for name,num in terms.items():
                            self.form[offset+degree][name]+=mult*num
        print("PASS",count,"joint stationary rows by direct product rule")

    def density(self):
        # The D6 square uses rows 8 |0><a| on a six-site block.
        first=self.offset
        label=self.label()
        assert label.startswith("D_6_")
        cols=set(self.data["indices"][self.data["indptr"][first]:self.data["indptr"][first+210]])
        support,={tuple(pt for pt,axis in self.raw[idx]) for idx in cols if len(self.raw[idx])==6}
        sitebits=[self.packed(self.bits[pt]) for pt in support]
        masks=[sum(bit for idx,bit in enumerate(sitebits) if val>>idx&1) for val in range(64)]
        basis=[idx for idx in range(64) if idx.bit_count()==3]
        for aa,bb in spin.upper(basis,2):
            outputs=[]
            for source in (bb,aa):
                row=Counter()
                for kk,mask in enumerate(masks):
                    weight=(-1)**((kk&source).bit_count())
                    labels=project(masks[aa^bb],mask)
                    COUNTS["retained" if labels else "omitted"]+=1
                    for shape,sign in labels:
                        row[shape]+=sign*weight
                outputs.append(spin.zeroes(row))
            assert outputs[0]==outputs[1]
            self.compare(outputs[0],1)
            self.offset+=1
        self.end(label,20,first)

    def mirror(self,op,axis):
        result=super().mirror(op,axis)
        if axis=="bond":
            for (xx,zz,num),(uu,vv,weight) in zip(op,result,strict=True):
                assert weight==num*(-1)**(xx.bit_count()+zz.bit_count())
                for source,target in ((xx,uu),(zz,vv)):
                    assert {(1-self.sites[b][0],self.sites[b][1]) for b in bits(source)}=={self.sites[b] for b in bits(target)}
        return result

def main():
    assert __debug__
    if sys.argv[1:]==["--test"]:
        assert resolve([(0,1,1)],[(0,1,1)])=={():1}
        assert resolve([(1,1,1)],[(1,1,1)],False)=={():-1}
        assert len(step([(0,1<<CENTER,1)],0))==8
        assert resolve([(1,0,1)],[(126,0,2)])=={}
        assert COUNTS["omitted"]==1
        print("PASS primitive orientation, commutator and omitted word")
        return
    assert len(sys.argv)==3 and sys.argv[1]=="--out"
    trial=Check()
    trial.run()
    assert len(trial.weights)==2 and all(len(gram)==40658 and len(station)==2872
                                         for gram,station,mu in trial.weights)
    assert all(0<=idx<2872 for idx in trial.station)
    with Path(sys.argv[2]).open("x") as stream:
        for degree,form in enumerate(trial.form):
            for shape,num in sorted(form.items()):
                if num:
                    print(json.dumps([degree,shape,num.numerator,num.denominator]),file=stream)
    print("PASS exact literal dual Q,O,B,S projections for both slices",dict(COUNTS),
          "class counts",[len(spin.zeroes(form)) for form in trial.form])

if __name__=="__main__":
    main()
