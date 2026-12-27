"""Hermitian Pauli words on the 42 by 42 box.

Copyright (C) Dave Goel 2026-now. All rights reserved.
See ../../../LICENSE and ../../../NOTICE.
"""
import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

# Hermitian Pauli word = i^(#Y) X^horizontal Z^vertical. A site is a single bit.
SIDE = 42
CENTER = 20 * SIDE + 20
NEIGHBORS = (1, -1, SIDE, -SIDE, SIDE+1, SIDE-1, -SIDE+1, -SIDE-1)
BINARY = "bffcfce87256e261a07961205a4f4a79924ff6aa25203eb8fd415b8ace5cecde"

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit

def multiply(first, second):
    x1,z1 = first
    x2,z2 = second
    xx, zz = x1 ^ x2, z1 ^ z2
    phase = ((x1&z1).bit_count() + (x2&z2).bit_count()
             + 2*(z1&x2).bit_count() - (xx&zz).bit_count()) % 4
    return (xx,zz),phase

def bonds(mask):
    seen = set()
    for bit in bits(mask):
        index = bit.bit_length()-1
        row,col = divmod(index,SIDE)
        assert min(row,col)>0 and max(row,col)<SIDE-1
        for shift in NEIGHBORS:
            pair = bit | (1 << (index+shift))
            if pair not in seen:
                seen.add(pair)
                yield pair,int(abs(shift) not in (1,SIDE))

def raise_order(terms):
    # Integer coefficients relative to i^order / 2^(order+1).
    output = Counter()
    for ((xx,zz),degree),num in terms.items():
        for pair,slope in bonds(xx|zz):
            for operator in ((pair,0),(pair,pair),(0,pair)):
                key,phase = multiply(operator,(xx,zz))
                if phase % 2:
                    output[key,degree+slope] += (2-phase)*num
    return {key:num for key,num in output.items() if num}

def spin_powers():
    result=[]
    current={((0,1<<CENTER),0):1}
    for order in range(4):
        terms=defaultdict(list)
        for ((xx,zz),degree),num in current.items():
            assert (xx&zz).bit_count()%2 == order%2
            assert (xx|zz).bit_count() <= order+1
            terms[xx,zz].append((degree,num))
        print("ad",order,"words",len(terms),"coefficient terms",len(current))
        result.append(terms)
        if order<3:
            current=raise_order(current)
    return result

@lru_cache(maxsize=130000)
def orbit(pairs):
    if not pairs:
        return ()
    orientations=[]
    for ex,ey in itertools.product((-1,1),repeat=2):
        for xx,yy in ((128,1),(1,128)):
            def transform(point):
                return ex*xx*point[0]+ey*yy*point[1]
            edges=sorted(tuple(sorted((transform(aa),transform(bb)))) for aa,bb in pairs)
            origin=edges[0][0]
            orientations.append(tuple((aa-origin,bb-origin) for aa,bb in edges))
    return min(orientations)

def points(mask):
    return tuple(divmod(bit.bit_length()-1,SIDE) for bit in bits(mask))

def match(sites):
    if not sites:
        yield ()
    for index in range(1,len(sites)):
        for rest in match(sites[1:index]+sites[index+1:]):
            yield ((sites[0],sites[index]),)+rest

@lru_cache(maxsize=60000)
def normal(xx,zz):
    axes = xx&~zz, xx&zz, zz&~xx
    if any(mask.bit_count()%2 for mask in axes):
        return ()
    assert (xx|zz).bit_count()<=6
    return tuple(orbit(red+green+blue) for red,green,blue in
                 itertools.product(*(match(points(mask)) for mask in axes)))

def decode(raw):
    xx=zz=0
    for row,col,parity,axis in raw:
        if axis==-1:
            assert (row,col,parity)==(-1,-1,-1)
            continue
        assert -20<=row<=21 and -20<=col<=21 and parity==(row+col)%2
        bit=1<<(CENTER+SIDE*row+col)
        assert not (xx|zz)&bit and axis in (1,2,3)
        if axis&1: xx |= bit
        if axis&2: zz |= bit
    assert (xx|zz).bit_count()<=6
    return normal(xx,zz)

def split(xx, zz):
    sites = (xx|zz).bit_count()
    counts = ((xx & ~zz).bit_count(), (xx&zz).bit_count(), (zz & ~xx).bit_count())
    assert sum(counts) == sites and sites <= 7
    if any(count % 2 for count in counts):
        return ()
    assert sites <= 6
    classes = normal(xx, zz)
    assert classes
    return classes


def test():
    assert multiply((1,0),(0,1)) == ((1,1),3)
    assert multiply((0,1),(1,0)) == ((1,1),1)
    assert sorted(Counter(split(3 | (3<<SIDE),0)).values()) == [1,2]
    assert split(127,0) == () and split(1,2) == ()
    assert split(0,0) == ((),)
    try:
        split(255,0)
    except AssertionError:
        return
    raise AssertionError("invalid eight-site support accepted")


if __name__=="__main__":
    import sys
    assert __debug__ and sys.argv[1:]==["--test"]
    test()
    print("PASS Pauli phase, multiplicity, odd and support controls")
