"""Small independent checks on the geometric and tree-count interfaces."""
from functools import lru_cache
from itertools import combinations
from math import comb


def det(y, i, j, k):
    return (j-i)*(y[k]-y[i]) - (k-i)*(y[j]-y[i])


def paste(y):
    m = len(y)-1
    z = [-v for v in y] + [-y[-1]-v+y[0] for v in y[1:]]
    h = max(0, max(-det(z, i, j, k) for i, j, k in combinations(range(len(z)),3)))+1
    return [v + h*max(0, i-m) for i, v in enumerate(z)]


def color(s, i, j):
    if s == 0:
        return True
    m = 1 << (s-1)
    if j <= m:
        return not color(s-1, i, j)
    if m <= i:
        return not color(s-1, i-m, j-m)
    return True


def maximal_cliques(adj):
    # Bron--Kerbosch with a pivot on the compatibility graph.
    def go(p, x):
        if not p:
            return int(x == 0)
        pivot = ((p | x) & -(p | x)).bit_length()-1
        todo = p & ~adj[pivot]
        count = 0
        while todo:
            bit = todo & -todo
            nb = adj[bit.bit_length()-1]
            count += go(p & nb, x & nb)
            p ^= bit
            x |= bit
            todo ^= bit
        return count
    return go((1 << len(adj))-1,0)


@lru_cache(None)
def trees(s, i, j, phase):
    if i+1 == j:
        return 1
    if color(s,i,j) != phase:
        return 0
    return sum(trees(s,i,k,phase)*trees(s,k,j,phase) for k in range(i+1,j))


def audit(s,y):
    n = len(y)
    if n != 2**s+1:
        raise ArithmeticError('point count')
    for i, j, k in combinations(range(n),3):
        v = det(y,i,j,k)
        if v == 0 or (v > 0) != color(s,i,k):
            raise ArithmeticError('ordered orientations')
    edges = list(combinations(range(n),2))
    adj = [0]*len(edges)
    for a,b in combinations(range(len(edges)),2):
        i,j = edges[a]
        k,l = edges[b]
        crossed = det(y,i,j,k)*det(y,i,j,l) < 0 and det(y,k,l,i)*det(y,k,l,j) < 0
        prediction = color(s,i,j) == color(s,k,l) and (i < k < j < l or k < i < l < j)
        if crossed != prediction:
            raise ArithmeticError('crossing')
        if not crossed:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    u = trees(s,0,n-1,True)
    m = (n-1)//2
    l = trees(s,0,m,False)*trees(s,m,n-1,False) if s else 1
    # Distinct phases never cross. Their maximal choices combine independently.
    def phase_count(phase):
        ix = [i for i,(a,b) in enumerate(edges) if color(s,a,b) == phase]
        graph = [sum(((adj[i] >> j) & 1) << t for t,j in enumerate(ix)) for i in ix]
        return maximal_cliques(graph)
    num = phase_count(True)*phase_count(False) if s <= 4 else None
    if num is not None and u*l > num:
        raise ArithmeticError('tree inequality')
    convex = comb(2*(n-2), n-2)//(n-1)
    if s <= 4 and num != (1,1,2,424,975419632)[s]:
        raise ArithmeticError('small exact count')
    if s == 3 and num != convex - 5:
        raise ArithmeticError('nine-point comparison')
    if s == 4 and not 100*convex < num < 101*convex:
        raise ArithmeticError('seventeen-point comparison')
    print(f's={s}, n={n}, upper={u}, lower={l}, product={u*l}, enumerated={num}, convex={convex}')


if __name__ == '__main__':
    y=[0,0]
    for s in range(6):
        audit(s,y)
        y=paste(y)
