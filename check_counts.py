#!/usr/bin/env python3
"""Independent checks of the displayed values. Uses the Python standard library.

Run with python3 check_counts.py. All tests are over integers or exact rationals.
The direct generation of ideals uses neither of the two recurrences.
None of the finite tests substitutes for a general theorem.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def available(j):
    return 2*j*j - j + 1


def direct(last):
    # Identical attachment pairs receive identical children in every ideal.
    root = (0, 1, 2)
    seed = (1, 2)
    born, origin = {}, {}

    def children(p):
        if p not in born:
            first = len(root) + 2*len(born)
            born[p] = (first, first+1)
            for z in born[p]:
                origin[z] = p
        return born[p]

    def choices(I):
        if not I:
            return {seed}
        pts = set(root)
        reserved = set(combinations(root, 2))
        for u, v in I:
            x, y = children((u, v))
            pts.update((x, y))
            reserved.update(combinations(sorted((u, v, x, y)), 2))
        assert len(pts) == 2*len(I)+3
        assert len(reserved) == 6*len(I)+2
        return set(combinations(sorted(pts), 2)) - reserved

    rows = []
    ideals = {frozenset()}
    for j in range(last+1):
        tally = Counter()
        following = set()
        for I in ideals:
            nonmax = {origin[z] for p in I for z in p if z in origin}
            assert nonmax <= I
            tally[len(I)-len(nonmax)] += 1
            if j < last:
                opts = choices(I)
                assert len(opts) == available(j)
                for p in opts:
                    children(p)
                    following.add(I | {p})
        rows.append(tally)
        if j:
            print(f"Direct generation, j={j}: {len(ideals)} ideals, row {dict(sorted(tally.items()))}")
        ideals = following
    return rows


def verify_counts(last=60, direct_to=5):
    enumerated = direct(direct_to)
    # At j=0 this is the empty ideal, not a sentinel in the F array.
    original = [Counter({0: 1}), Counter({1: 1})]
    A, first = [1], [0]
    for j in range(1, last+1):
        if j >= 2:
            outgoing = Counter()
            i = j-1
            for ell, number in original[i].items():
                n2 = 4*comb(ell, 2)
                n1 = 2*ell*(2*i+1-2*ell)
                n0 = available(i)-n1-n2
                assert min(n0, n1, n2) >= 0
                for t, amount in enumerate((n0, n1, n2)):
                    if amount:
                        outgoing[ell+1-t] += number*amount
            assert 0 not in outgoing and all(v % u == 0 for u, v in outgoing.items())
            original.append(Counter({u: v//u for u, v in outgoing.items()}))
        row = original[j]
        if j <= direct_to:
            assert row == enumerated[j]
        # Independent integer recurrence from the marked-deletion bijection.
        terms = [(-1)**(h-1)*A[j-h]*comb(available(j-h), h) for h in range(1, j+1)]
        A.append(sum(terms))
        first.append(sum(h*x for h, x in enumerate(terms, 1)))
        assert A[j] == sum(row.values()) and first[j] == row[1]
        for h in range(j+1):
            assert sum(comb(l, h)*v for l, v in row.items()) == A[j-h]*comb(available(j-h), h)
        assert 0 < first[j] <= 8**(j-1)*factorial(j)
        if j > 1:
            assert first[j] >= (4*(j-1)-2)*first[j-1]
        if j >= 4:
            bound = Fraction(4, 31) if j == 4 else Fraction(29, 1904)
            assert Fraction(available(j-1), first[j]) <= bound
            assert Fraction(1, first[j-1]) <= bound
    assert first[1:10] == [1, 2, 12, 124, 1904, 39672, 1056688, 34522640, 1342530816]
    print(f"All rows and binomial moments agree for 1 <= j <= {last}.")
    print(f"F(j,1) for j=1,...,9: {first[1:10]}")
    for k, expected in [(12, 15), (24, 41715), (36, 1378151859), (48, 186535104413523)]:
        D = sum(first[1:k//4+1])
        assert D == expected
        L = Fraction(2*D+1, 12*D+4)
        assert L - Fraction(1, 6) == Fraction(1, 36*D+12)
        print(f"k={k:2d}, D={D}, pi={L}")
    assert L == Fraction(373070208827047, 2238421252962280)


def verify_divisors():
    for d in (6, 12):
        ds = [j for j in range(1, d) if d % j == 0]
        # A size j can occur at most d/j-1 times in a multiset avoiding d.
        maximum = 0
        for counts in product(*(range(d//j) for j in ds)):
            reachable = 1
            for j, count in zip(ds, counts):
                for _ in range(count):
                    reachable |= reachable << j
            if not reachable & (1 << d):
                maximum = max(maximum, sum(counts))
        assert maximum == d-1
        print(f"Proper divisors of {d}: largest length avoiding subsum {d} is {maximum}.")
    for limit, expected in [(22, [271, 367, 1207]), (11, [315, 411, 1251])]:
        values = [Fraction(4, 5)*(c-limit)-1 for c in [91, 115, 325]]
        assert [5*x for x in values] == expected
        print(f"L={limit}: a=1,2,4 gives " + ", ".join(map(str, values)) +
              f", margin at a=2 is {values[1]-72}.")


def verify_blocks():
    # Arithmetic stress tests under the necessary numerical restrictions.
    # This does not claim that all these arrays can occur in a triple system.
    for row, N, rho, cost, cap4, cap6 in [
        ('I', 31, 14, 92, 97, 316), ('II', 150, 75, 450, 450, 1500)
    ]:
        assert 15*N-4*cost == cap4 and 28*N-6*cost == cap6
        m4 = m6 = 0
        # u=paired, s=shadow, x,y=partial/full contacts, z,t=retained/transferred
        # link ends. r counts links before transfer. Only 0,1,>=2 matter for r
        # above max(z,t). There are at most 15 distinct incident link pairs.
        for u,s,x,y,z,t in product(range(2),range(2),range(5),range(5),range(5),range(2)):
            if x+y+z > 4 or (x+y == 2 and s and y) or (x+y >= 3 and s+y > 1):
                continue
            for r in range(max(z,t), max(2,z,t)+1):
                for marks in (range(16-z-x-y-s) if row == 'I' else (0,)):
                    for ext in (0, 1):
                        active = r+marks+ext
                        if ext and active > 1:
                            continue
                        if active >= 2 and y+t+s+u > 1:
                            continue
                        if row == 'II' and x == 4 and s and ext:
                            continue
                        # For a fixed type only its largest possible cost is needed.
                        for long,extra in ([(0,0)] if active else
                                ([(0,0),(15,0)] if row=='I' else [(0,0),(5,0),(0,15)])):
                            if (long or extra or u and active) and (s or x+y >= 2 and y):
                                continue
                            price = (12 if long else 10) if row=='I' else 50
                            bill = (N*(s+y)+price*x+rho*(z+t)+marks+(26 if row=='I' else 150)*ext
                                    +(2 if row=='I' else 30)*long+3*extra)
                            m4 = max(m4, 2*bill+u*N)
        # b contacts, y paid fully by B, x paid in part, r of these on long pairs.
        for b in range(29):
            xy = [(0,b)] if b <= 2 else [(x,y) for x in range(13) for y in range(2) if x+y <= b]
            for x,y in xy:
                for r in range(x+1):
                    for s in range(2 if b else 6):
                        if b >= 3 and s+y > 1:
                            continue
                        twos = 0 if b else 2
                        limit = min(28+r-x, 3 if row=='II' and b>=3 else 28)
                        if s or b>=3 and y:
                            limit = 0
                        for long,extra,charge in [(limit,0,1)] + ([(0,28,0)] if row=='II' else []):
                            partial = 19*r+21*(x-r) if row=='I' else 100*x
                            bill = N*(s+twos+y)+2*rho*charge+partial+(2 if row=='I' else 30)*long+3*extra
                            m6 = max(m6, bill)
        assert m4 <= 2*cap4 and m6 <= cap6
        print(f"Row {row}, numerical test bounds including neighbour: four {Fraction(m4,2)} <= {cap4}, six {m6} <= {cap6}.")
    assert 26+31+4*10 == 15+13*4+30 == 97
    assert 28+max(31,4*10) == 68 and 150+max(150,4*50) == 350
    assert 4+4*5 == 6+2*4+2*5 == 24 and 24+5+7 == 36


def verify_fixed_ideal(last=60):
    """Independent checks of the optional inversion theorem.

    Compare the extension recurrence, with its initial column at b,
    with the signed recurrence followed by binomial inversion.
    At b=j=0 the empty ideal counts once. The paper array F(0,0)
    instead uses a sentinel. That entry does not occur in the problem.
    """
    count = 0
    for b in range(last+1):
        ext = Counter({0: 1})
        totals = [0]*b+[1]
        for j in range(b,last+1):
            if j>b:
                i = j-1
                bank = Counter()
                for l,num in ext.items():
                    two = 4*comb(l,2)
                    one = 2*l*(2*i+1-2*l)
                    zero = available(i)-one-two
                    assert min(zero, one, two) >= 0
                    for hit,n in enumerate((zero,one,two)):
                        if n:
                            bank[l+1-hit] += n*num
                assert all(m>0 and n%m==0 for m,n in bank.items())
                ext = Counter({m:n//m for m,n in bank.items()})
                totals.append(sum((-1)**(h-1)*totals[j-h]*comb(available(j-h),h)
                                  for h in range(1,j-b+1)))
            assert sum(ext.values())==totals[j]
            moments = [totals[j-h]*comb(available(j-h),h) for h in range(j+1)]
            for m in range(j+1):
                value = sum((-1)**(h-m)*comb(h,m)*moments[h] for h in range(m,j+1))
                assert value == ext[m], (j,b,m,value,ext[m])
                count += 1
    assert count == sum((j+1)**2 for j in range(last+1))
    print(f"Fixed-ideal extension and marked inversion agree in {count} entries for 0 <= b,m <= j <= {last}.")


def verify_endpoints():
    for m in range(2, 85):
        K = 12*m
        for q in range(9, K//2, 2):
            assert q+(q+2)-1 <= K-1
            for u in range(1, max(11, q)+1, 2):
                s = q+u
                end = min(K, 2*s+8)-u
                assert s <= K-2 and q <= end <= min(K-1,4*q+25) and (end-q)%2 == 0
    assert 2*23+23+8 > 48-1 and min(48,2*(23+23)+8)-23 == 25
    print("Extension endpoints checked for 24 <= K <= 1008 in steps of 12.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions. Run without -O.")
    verify_counts()
    verify_fixed_ideal()
    verify_divisors()
    verify_blocks()
    verify_endpoints()
    print("All exact finite checks passed.")
