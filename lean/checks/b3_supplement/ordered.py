#!/usr/bin/env python3
"""Ordered Hermitian Pauli expansions of every moment.

Multiply first, inspect every output word, never discard by disjointness.
Copyright (C) Dave Goel 2026-now. All rights reserved.
See ../../../LICENSE and ../../../NOTICE.
"""
import argparse
import json
from collections import Counter
from pathlib import Path
import pauli


def offsets(order):
    if order % 2:
        return [(row,col) for row in range(order+1) for col in range(order+1)]
    limit = {0:20, 2:6, 4:2}[order]
    return [(row,col) for row in range(limit+1) for col in range(limit-row+1)]


def shifted(left, row, col):
    for (xx,zz), coeffs in left.items():
        for rr,cc in pauli.points(xx|zz):
            assert max(rr+row, cc+col)<pauli.SIDE
        shift = row*pauli.SIDE + col
        yield (xx<<shift,zz<<shift),coeffs


def literal(powers,order,row,col):
    """Expand in units (-1)^(row+col)/2^(order+2). The left adjoint leaves i^(order mod 2)."""
    left = powers[order//2]
    right = powers[(order+1)//2]
    totals, counts = Counter(),Counter()
    for first, vector in shifted(left,row,col):
        for second, other in right.items():
            (xx,zz),phase = pauli.multiply(first,second)
            phase = (phase+order%2)%4
            classes = pauli.split(xx,zz)
            # c_omit is the stream of all odd-axis terms with their exact complex
            # coefficients, including imaginary and seven-site contributions.
            if not classes:
                counts["omitted"]+=1
                counts["seven"]+=int((xx|zz).bit_count()==7)
                counts["disjoint"]+=int(not ((first[0]|first[1]) & (second[0]|second[1])))
            else:
                assert phase%2 == 0
                counts["retained"]+=1
            for deg1,num1 in vector:
                for deg2,num2 in other:
                    degree = deg1+deg2
                    amplitude = (1-2*(phase//2))*num1*num2
                    assert 0<=degree<=order and amplitude
                    if classes:
                        for shape in classes:
                            totals[degree,shape] += amplitude
                    else:
                        # Process the exact term, whose pairing list is empty.
                        counts["omit_d"+str(degree)]+=1
                        counts["imaginary"]+=phase%2
    assert counts["omitted"]+counts["retained"] == len(left)*len(right)
    factor = (-1)**(row+col)
    return [(degree,shape,factor*num) for (degree,shape),num in sorted(totals.items()) if num],counts


def test():
    pauli.test()
    powers=pauli.spin_powers()
    assert literal(powers,0,0,0)[0]==[(0,(),1)]
    assert literal(powers,0,1,0)[0]==[(0,((0,1),),-1)]
    assert literal(powers,1,1,0)[1]["disjoint"]>0
    assert [len(offsets(n)) for n in range(6)]==[231,4,28,16,6,36]
    print("PASS ordered coefficients, origin, sign, domain, disjoint control")


def run(out):
    powers=pauli.spin_powers()
    with Path(out).open("x") as stream:
        for order in range(6):
            total = Counter()
            for row,col in offsets(order):
                coefficients,counts = literal(powers,order,row,col)
                total.update(counts)
                print(json.dumps([order,row,col,coefficients,dict(counts)],separators=(",",":")),file=stream)
            print("ORDER",order,"ordered displacements",len(offsets(order)),dict(total))
            if order==5:
                assert total["seven"]>0
    print("PASS all ordered moment products including every odd disjoint term")


if __name__=="__main__":
    assert __debug__
    cli=argparse.ArgumentParser()
    task=cli.add_mutually_exclusive_group(required=True)
    task.add_argument("--test",action="store_true")
    task.add_argument("--out")
    args=cli.parse_args()
    test() if args.test else run(args.out)
