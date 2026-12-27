"""Exact formulas and compressed rooted sources for connected induced sets in block graphs."""
from fractions import Fraction
from itertools import combinations
from argparse import ArgumentParser

def parameters(n, b):
    if type(n) is not int or type(b) is not int or not (n >= 2 and 1 <= b < n):
        raise ValueError("n and b must be integers, n >= 2 and 1 <= b <= n-1")
    return n - 1 - b, b - 1

def extremes(n, b):
    """Return (minimum, maximum). No graph generation."""
    d, k = parameters(n, b)
    low = (4 << d) + 2*k*((1 << (d//2)) + (1 << ((d+1)//2))) + k*(k-1)//2 - b
    high = (1 << (n-1)) + (1 << (n-b)) + b - 2
    return low, high

def ends(n, b, p):
    """The chain as maximal blocks. A first surplus p and last surplus d-p."""
    d, k = parameters(n,b)
    if b == 1:
        if p is not None: raise ValueError("a single block has no cut")
        return (tuple(range(n)),)
    if type(p) is not int or not 0 <= p <= d: raise ValueError("invalid end split")
    left = (0,1) + tuple(range(b+1,b+1+p))
    right = (b-1,b) + tuple(range(b+1+p,n))
    return (left,) + tuple((j,j+1) for j in range(1,b-1)) + (right,)

def fan(n, b):
    d, k = parameters(n,b)
    return (tuple(range(d+2)),) + tuple((0,j) for j in range(d+2,n))

def edge_list(blocks):
    for block in blocks:
        yield from combinations(block,2)

def cuts(d, x):
    """First nonnegative forward difference, including the possible adjacent tie."""
    x = Fraction(x)
    if type(d) is not int or d < 0 or x < 1: raise ValueError("need d >= 0 and x >= 1")
    z = x + 1
    def diff(p):
        return (z.numerator << p) - (z.denominator << (d-p))
    lo, hi = 0,d
    while lo < hi:
        p = (lo+hi)//2
        if diff(p) < 0: lo = p+1
        else: hi = p
    return (lo,lo+1) if lo < d and diff(lo)==0 else (lo,)

def weighted(n,b,x=1):
    """Exact envelopes of s+x*h and the left cuts of all oriented lower sources."""
    d,k=parameters(n,b)
    x=Fraction(x)
    if x < 1: raise ValueError("weight must be at least 1")
    choices = cuts(d,x) if k else (None,)
    p = choices[0] if k else 0
    cost = (x+1)*(1 << p) + (2 << (d-p))
    low = (x+1)*(2 << d) + k*cost + k*(k-1)//2 - b
    high = x*(1 << (n-1)) + (2 << d) + b - 2
    return low,high,choices

def rooted(n,b,x=1):
    """Lazy output of the two tied source families (blocks, allowed roots) before quotient."""
    x = Fraction(x)
    low,high,choices = weighted(n,b,x)
    for p in choices:
        blocks = ends(n,b,p)
        roots = range(n) if x==1 or b==1 else (0,*range(b+1,b+1+p))
        if x>1 and b>1 and 2*p==n-1-b:
            roots = (*roots,b,*range(b+1+p,n))
        yield 'min',low,blocks,roots
    yield 'max',high,fan(n,b),(range(n) if x==1 or b==1 else (0,))

def representatives(n,b):
    """Unrooted: opposite orientations of a balanced pair are isomorphic."""
    d,k=parameters(n,b)
    return ends(n,b,d//2 if k else None), fan(n,b)

def decimal(value):
    """Render nonnegative integers without changing Python's global digit limit."""
    if value < 0: raise ValueError("nonnegative integer required")
    chunks = []
    while value >= 10**9:
        value, part = divmod(value,10**9)
        chunks.append(f"{part:09d}")
    return str(value) + ''.join(reversed(chunks))

if __name__ == '__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int)
    ap.add_argument('b',type=int)
    ap.add_argument('--blocks',action='store_true')
    args=ap.parse_args()
    try:
        low,high=extremes(args.n,args.b)
        print("minimum",decimal(low),"maximum",decimal(high))
        if args.blocks:
            for side,blocks in zip(("min","max"),representatives(args.n,args.b)):
                print(side,blocks)
    except ValueError as exc:
        ap.error(str(exc))
