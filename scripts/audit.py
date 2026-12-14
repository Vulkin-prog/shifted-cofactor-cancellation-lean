#!/usr/bin/env python3
"""Independent finite checks for Pouly, Zenodo 24578832. Standard library only."""
import itertools
import json
import math
from decimal import Decimal as R, localcontext
from fractions import Fraction as Q

def factors(n):
    out = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out

def omega(n):
    return len(factors(n))

def sf(n):
    f = factors(n)
    return len(set(f)) == len(f)

def layers():
    pairs = hits = sq = exchanges = 0
    examples = []
    for D in [1, 2, 3, 5, 8, 13, 20, 35, 64, 97, 127, 193]:
        for A in [2, 7, 20, 31, 56, 128, 192]:
            freq = {}
            win = range(A+1, 2*A+1)
            layer = {}
            for d in range(D+1, 2*D+1):
                layer.setdefault(omega(d), []).append(d)
            for k, bank in layer.items():
                for d in bank:
                    for m in win:
                        n = d*m
                        comp = {e for e in bank if n % e == 0 and e != d}
                        exchanges += len(comp)
                        for other in comp:
                            u = math.gcd(d, other)
                            x,y = d//u,other//u
                            assert x > 1 and y > 1 and x < 2*y and y < 2*x
                            assert m % y == 0 and omega(x) == omega(y)
                            v = m // y
                            assert omega(v) - omega(u) == omega(m) - k
                        pairs += 1
                        hits += not comp
                        sq += (not comp and sf(m+1))
                        freq.setdefault((n,k),[]).append((d,m))
            for (n,k),lst in freq.items():
                assert {d for d,m in lst} == {d for d in layer[k] if n % d == 0 and n//d in win}
                assert sum(Q(1,d*m) for d,m in lst) == Q(len(lst),n)
            if (D,A) in [(20,20),(97,128),(193,7)]:
                for k,bank in layer.items():
                    mass,good = Q(0),Q(0)
                    for d in bank:
                        for m in win:
                            mass += Q(1,d*m)
                            if sf(m+1) and sum(d*m % e == 0 for e in bank) == 1:
                                good += Q(1,d*m)
                    examples.append(dict(D=D,A=A,k=k,joint_mass=str(good/mass)))
    bank = [d for d in range(21,41) if 360%d == 0 and omega(d)==4]
    compatible = [(d,360//d,(-1)**omega(360//d+1)) for d in bank if 9 < 360//d <= 15]
    assert bank == [24,36,40] and compatible == [(24,15,1),(36,10,-1)]
    return dict(pairs=pairs,unique=hits,unique_and_squarefree=sq,ordered_rivals=exchanges,
                exact_examples=examples,layer_360=bank,window_360=compatible)

def square_sieve():
    count = 0
    primes = (2,3,5,7)
    M = math.prod(primes)**2
    for mask in itertools.product([0,1],repeat=len(primes)):
        P = {p for p,m in zip(primes,mask) if m}
        units = [m for m in range(M) if math.gcd(m, math.prod(P))==1]
        for b in (1,2,3,6,7,15,35,210):
            exact = Q(sum(all((m+b) % (p*p) != 0 for p in primes) for m in units),len(units))
            pred = math.prod((1 if b%p==0 else 1-Q(1,p*(p-1))) if p in P else
                             1-Q(1,p*p) for p in primes)
            assert exact == pred and exact >= Q(8,21)
            count += 1
    return count

def lists():
    count = 0
    for m in range(1,100):
        for s in range(1,m+3):
            h = min(s,m)
            B = [{(i+j)%m for j in range(h)} for i in range(m)]
            assert all(len(b)==h for b in B)
            assert all(sum(x in b for b in B)==h for x in range(m))
            count += 1
    return count

def allocations():
    # Multiply the intervals [u/2,u) by two. Counting between successive
    # endpoints gives an exact multiplicative check of the integral in log z.
    tests = 0
    for w in range(1,401):
        cells = {}
        for u in range(1,w+1):
            if w % u == 0:
                cells.setdefault(omega(u),[]).append(u)
        for j,B in cells.items():
            edges = sorted(set(B) | {2*i for i in B})
            prod = Q(1)
            for a,b in zip(edges,edges[1:]):
                prod *= Q(b,a)**sum(u<=a<2*u for u in B)
            assert prod == 2**len(B)
            tests += 1
    return tests

def moments():
    tests = 0
    for m in range(1,7):
        for u in itertools.product((1,1+1j), repeat=m):
            A = sum(round((x*x.conjugate()).real) for x in u)
            W = sum(round((x*x.conjugate()).real)**2 for x in u)
            s2=s4=0
            for phases in itertools.product((1,-1,1j,-1j),repeat=m):
                z = sum(x*y for x,y in zip(u,phases))
                b = int(z.real)**2 + int(z.imag)**2
                s2 += b
                s4 += b*b
            assert (s2,s4)==(4**m*A,4**m*(2*A*A-W))
            tests += 1
    return tests

def threshold():
    with localcontext() as ctx:
        ctx.prec=60
        r0,r1=R("0.5"),R("0.6")
        J=lambda r: (1+r)*(1+r).ln()-r*r.ln()
        K=lambda r: (lambda t:r*(1+t).ln()+1/t)((1+(1+4*r).sqrt())/(2*r))
        def bisect(f,lo,hi):
            assert f(lo)<1<f(hi)
            for _ in range(150):
                mid=(lo+hi)/2
                if f(mid)<1:
                    lo=mid
                else:
                    hi=mid
            return format(lo,'.34f')
        return dict(J_root=bisect(J,r0,r1),K_root=bisect(K,R('0.4'),r0),
                    half_J=str(J(r0)),half_K=str(K(r0)))

if __name__ == '__main__':
    print(json.dumps(dict(threshold_decimal=threshold(),dyads=layers(),local_tests=square_sieve(),
                          cyclic_tests=lists(),allocation_tests=allocations(),phase_tests=moments()),
                     indent=2,sort_keys=True))
