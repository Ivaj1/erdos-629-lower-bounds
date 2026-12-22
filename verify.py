"""Exact check of the numerical part of PROOF.md (Python standard library, a second or two).
For given k and T: if a bipartite graph with t <= T vertices is not k-choosable, some q >= k satisfies both inequalities with t = T.
We try all q with q(q-1) <= k(k-1)T.  A brute-force test of the statements (a), (b) and of the counts for small cases follows."""
from math import comb
import itertools, random
def possible(k,T):
    q=k
    while q*(q-1)<=k*(k-1)*T:
        if q*(-(-(q-1)//(k-1)))<=k*T and all(2*comb(q,r)<=T*(comb(q-k,r)+comb(q-k,q-r)) for r in range(q+1)): return q
        q+=1
    return None
for k,b in ((2,6),(3,12),(4,26),(5,48),(6,89),(7,168),(8,320),(9,613),(10,1181)):
    assert possible(k,b-1) is None and possible(k,b) is not None
    print(f'n({k}) >= {b}   (the two inequalities have a solution for t = {b}, with q = {possible(k,b)})')
# counts used in inequality 1
for q in range(2,9):
    for k in range(1,q+1):
        T=set(range(k))
        for r in range(q+1):
            S=[set(s) for s in itertools.combinations(range(q),r)]
            assert sum(not(T&s) for s in S)==comb(q-k,r) and sum(T<=s for s in S)==comb(q-k,q-r)
# statement (b) against a direct search for list colourings of complete bipartite graphs, k = 2
random.seed(1); bad=0
for _ in range(20000):
    q=random.randint(2,5); L=[random.sample(range(q),2) for _ in range(random.randint(2,7))]; p=random.randint(1,len(L)-1); P,N=L[:p],L[p:]
    col=any(not(set(x)&set(y)) for x in itertools.product(*P) for y in itertools.product(*N))
    cut=any(all(set(l)&set(S) for l in P) and all(set(l)-set(S) for l in N) for r in range(q+1) for S in itertools.combinations(range(q),r))
    assert col==cut; bad+=not col
    if not col: assert len(L)>=6
print('checked: counts for q <= 8; statement (b) on 20000 random list assignments,',bad,'of them without a colouring, all with at least 6 vertices')
# Composition (Proposition 2): signed families are pairs (P,N); blocked(S) means: some T in P misses S or some T in N lies in S
def ok(P,N,q): return all(any(not T&S for T in P) or any(T&~S==0 for T in N) for S in range(1<<q))
def compose(P,N,q,p,n,r):
    def prod(F,G): return [sum(t<<(r*i) for t,i in zip(c,[i for i in range(q) if T>>i&1])) for T in F for c in itertools.product(G,repeat=bin(T).count('1'))]
    return prod(P,p),prod(N,n),q*r
tri=[3,5,6]; k24=([0b0101,0b1001,0b0110,0b1010],[0b0011,0b1100])
for name,(P,N,q) in (('K3 on both sides',(tri,tri,3)),('K_{2,4}',(*k24,4))):
    assert ok(P,N,q)
    for (p,n,r) in ((tri,tri,3),(*k24,4)):
        if q*r<=12: A,B,m=compose(P,N,q,p,n,r); assert ok(A,B,m) and all(bin(T).count('1')==4 for T in A+B); print('composition 2 x 2:',name,len(A),'+',len(B),'lists of size 4 on',m,'colours: no colouring')
X=[[0,1],[2,3],[4,5],[6,7]]; Z=[[8,9],[8,10],[9,10]]; b=lambda s:sum(1<<x for x in s)
P=[b(x+z) for x in X for z in Z]; N=list(P)
for c in itertools.product((0,1),repeat=4): (P if sum(c)%2 else N).append(b([X[i][c[i]] for i in range(4)]))
assert ok(P,N,11) and len(P)==len(N)==20; print('n(4) <= 40 with 20 + 20 lists; so n(8) <= 3*20^2 + 3*20^2 =',6*400)
