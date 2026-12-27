"""Discriminating cases against the subset definition. No enumeration of block graphs."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fractions import Fraction as F
from extremes import extremes, parameters, ends, fan, edge_list, cuts, weighted, rooted, representatives, decimal
from controls import original, edges

def get_actual(n,blocks):
    V=set(range(n)); E=set(edge_list(blocks))
    assert len(E)==sum(len(K)*(len(K)-1)//2 for K in blocks)
    assert set().union(*map(set,blocks))==V
    C=original(V,E,0)[1]
    return [(sum(r in s for s in C),sum(r not in s for s in C)) for r in range(n)]

def check_rows(n,b,side,blocks,profiles):
    # Formulas indexed by the explicit labels in extremes.ends and extremes.fan.
    # Compare every root, including roots that are inactive at the chosen weight.
    d,k=parameters(n,b)
    if side=='min':
        i=len(blocks[0])-2
        j=d-i
        assert b==1 or len(blocks[-1])==j+2
    for r,(h,s) in enumerate(profiles):
        if b==1:
            expected=1<<(n-1)
        elif side=='max':
            if r==0: expected=1<<(n-1)
            elif r<d+2: expected=(1<<d)*(1+(1<<k))
            else: expected=1+(1<<(n-2))
        elif 1<=r<=k:
            expected=((2<<i)+r-1)*((2<<j)+k-r)
        else:
            assert (r in blocks[0]) != (r in blocks[-1])
            expected=(2<<d)+k*(1<<(i if r in blocks[0] else j))
        assert h==expected and h+s==sum(profiles[0]),(n,b,side,r,h,expected)

def check(n,b,x):
    d,k=parameters(n,b)
    z=x+1
    costs=[z*(1<<p)+(2<<(d-p)) for p in range(d+1)]
    active=tuple(p for p,c in enumerate(costs) if c==min(costs))
    assert cuts(d,x)==active
    low,high,ps=weighted(n,b,x)
    assert ps==(active if k else (None,))
    if x==1:
        assert (low,high)==extremes(n,b)
        assert representatives(n,b)==(ends(n,b,ps[0]),fan(n,b))
    for side,value,blocks,roots in rooted(n,b,x):
        assert len(blocks)==b
        profiles=get_actual(n,blocks)
        check_rows(n,b,side,blocks,profiles)
        vals=[s+x*h for h,s in profiles]
        assert set(roots)=={r for r,v in enumerate(vals) if v==value}
        assert min(vals)>=low and max(vals)<=high
        if x==1: assert len(set(vals))==1
    if k:
        p=ps[0]
        rev=lambda v:b-v if v<=b else n+b-v
        assert {tuple(sorted((rev(a),rev(c)))) for a,c in edge_list(ends(n,b,p))}==edges(ends(n,b,d-p))
    print('weighted',n,b,x,'minimum',low,'maximum',high,'min cuts',ps)

def tests():
    for n,b in [(2,1),(4,1),(4,3),(6,2),(6,3),(8,4),(8,7)]:
        check(n,b,1)
    for x in [F(2999,1000),3,F(3001,1000),7]:
        check(8,3,x)
    assert cuts(4,3)==(1,2) and cuts(4,F(2999,1000))==(2,) and cuts(4,F(3001,1000))==(1,)
    assert cuts(3,1)==(1,2)
    active=[get_actual(8,blocks)[0] for side,_,blocks,_ in rooted(8,3,3) if side=='min']
    assert active==[(36,66),(40,54)] and {s+3*h for h,s in active}=={174}
    false_pair=(min(h for h,s in active),min(s for h,s in active))
    assert false_pair not in active and 3*false_pair[0]+false_pair[1]==162
    print('common-source test',active,'same total 174; false mixed pair',false_pair,'would give 162')
    assert set(list(rooted(8,3,3))[1][3])=={0,3,4,5,6,7}
    for n,b in [(1,0),(2,0),(3,3),(4,5),(True,1),(3.5,1)]:
        try: extremes(n,b)
        except ValueError: continue
        raise AssertionError('invalid pair accepted')
    # Negative test: removing the separator is not freely reversible for non-twins.
    (h,s),C=original({0,1,2},{(0,1),(1,2)},0)
    joint=sum(0 in S and 1 in S for S in C)
    assert h==3 and joint==2 and h!=2*joint
    print('non-twin toggle rejected, h, joint',h,joint)
    assert list(rooted(8,3,'3/1'))==list(rooted(8,3,F(3)))
    assert decimal(0)=='0' and decimal(10**4500+34)=='1'+'0'*4498+'34'
    for wrong in [0,F(999,1000)]:
        try: weighted(8,3,wrong)
        except ValueError: continue
        raise AssertionError('out-of-domain weight accepted')
    print('exact rational input, weight domain, 4501-digit formatting PASS')
    print('all root-count table entries against the same graphs PASS')
    print('induced-subset and breakpoint checks PASS')

if __name__=='__main__': tests()
