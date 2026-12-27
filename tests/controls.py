"""Small witnesses only. Counts via induced connectivity, independently of (h,s)."""
from itertools import combinations, product
from math import prod
from fractions import Fraction as F

def edges(blocks):
    return {tuple(sorted(e)) for C in blocks for e in combinations(C,2)}

def connected(S,E):
    if not S: return False
    seen={min(S)}
    while True:
        nxt=seen | {v for e in E if set(e) <= S and seen.intersection(e) for v in e}
        if nxt==seen: return S==seen
        seen=nxt

def nonempty(V):
    for i in range(1,len(V)+1):
        for t in combinations(sorted(V),i): yield frozenset(t)

def original(V,E,r):
    C={S for S in nonempty(V) if connected(S,E)}
    h=sum(r in S for S in C)
    return (h,len(C)-h),C

def weighted_other(V,E):
    """Connected spanning edge selections per vertex subset, trees counted separately."""
    tree=sub=0
    for S in nonempty(V):
        A=[e for e in E if set(e)<=S]
        for i in range(len(S)-1,len(A)+1):
            for B in combinations(A,i):
                if connected(S,B):
                    sub+=1
                    tree+=i==len(S)-1
    return tree,sub

def root_join(*children):
    return prod(h for h,s in children),sum(s for h,s in children)

def clique(*children):
    assert children
    q=prod(h+1 for h,s in children)
    return q,q-1+sum(s for h,s in children)

def check(name,blocks,root,pair,distinguished=None):
    V=set().union(*map(set,blocks)) if blocks else {root}
    E=edges(blocks)
    assert len(V)==1+sum(len(c)-1 for c in blocks)
    assert len(E)==sum(len(c)*(len(c)-1)//2 for c in blocks)
    assert connected(V,E)
    actual,C=original(V,E,root)
    assert actual==pair,(name,actual,pair)
    if distinguished is not None:
        K=set(distinguished)
        a=sum(root in S for S in C)
        b=sum(root not in S and bool(K&S) for S in C)
        c=sum(not (K&S) for S in C)
        assert a==b+1 and a+b+c==len(C) and frozenset([root]) in C
        print('three classes',name,a,b,c)
    print(name,'(n,b)',(len(V),len(blocks)),'root',root,'(h,s)',actual,'N',len(C))
    return C

def lower_sources(lines,x):
    val={name:s+x*h for name,(h,s) in lines.items()}
    return {k for k,v in val.items() if v==min(val.values())}

def test():
    u=(1,0); e=clique(u); t=clique(u,u)
    check('unit',[],0,u)
    check('K4',[(0,1,2,3)],0,clique(u,u,u),(0,1,2,3))
    p=[(0,1),(1,2)]
    a=root_join(e,e); b=clique(e)
    C=check('P3_middle',p,1,a)
    assert check('P3_end',p,0,b)==C
    assert a==(4,2) and b==(3,3) and sum(a)==sum(b)==6
    assert [s+2*h for h,s in (a,b)]==[10,9]
    C1=check('close_edge',[(0,1,2)],1,t,(0,1,2))
    assert C1-C=={frozenset([0,2])} and C<=C1
    check('three_at_point',[(0,1),(0,2),(0,3)],0,root_join(e,e,e))
    check('three_cut_vertices',[(0,1,2),(0,3),(1,4),(2,5)],3,clique(clique(e,e)))
    check('three_cut_vertices_no_parent_side',[(0,1,2,3),(1,4),(2,5),(3,6)],0,
          clique(e,e,e),(0,1,2,3))
    lines={'middle':a,'end':b}
    exact={k for k,(h,s) in lines.items() if h+s==len(C)}
    assert exact==lower_sources(lines,1)=={'middle','end'}
    assert lower_sources(lines,F(1001,1000))=={'end'}
    mutant=lower_sources(lines,1)-{'middle'}
    assert mutant!=exact and exact-mutant=={'middle'}
    print('mutation: discard x=1-only source loses',sorted(exact-mutant))
    vals=[]
    for name,q,extra in [('a',a,[(4,5),(4,6)]),('b',b,[(4,5),(5,6)])]:
        base=[(0,1),(0,2,3),(2,4)]
        whole=root_join(e,clique(clique(q),u))
        check('nested_'+name,base+extra,0,whole)
        outer=original(set(range(5)),edges(base),4)[0]
        assert outer[0]==((1*2+1)*2+1)==7
        val=outer[1]+q[1]+outer[0]*q[0]
        assert val==sum(whole)
        vals.append(val)
    assert vals[0]-vals[1]==6
    print('nested x=1 -> 2 -> 6 -> 7; totals',vals)
    A=[(0,1,2,3),(3,4),(4,5)]
    B=[(0,1,2),(0,3,4),(0,5)]
    result=[]
    for z in (A,B):
        V=set(range(6)); E=edges(z)
        result.append((len(original(V,E,0)[1]),*weighted_other(V,E)))
    assert result==[(34,99,175),(39,79,105)]
    print('same (n,b)=(6,3) comparison (induced,subtree,connected non-induced)',result)
    print('controls PASS')
if __name__=='__main__': test()
