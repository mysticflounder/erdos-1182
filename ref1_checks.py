# /// script
# dependencies = ["sympy", "numpy", "networkx"]
# ///
"""Referee checks for proof.md (1182): symbolic identities, constants, and small exhaustive tests of Lemmas 1, 2."""
import itertools, random, sys
import sympy as sp, numpy as np, networkx as nx
from fractions import Fraction as Fr
l,p,d,x=sp.symbols('lambda pi delta x')
Phi=(l-p-d)*(2-p-d)-(l-sp.Rational(2,5))*(2-2*p-d)
assert sp.expand(sp.diff(Phi,l)-p)==0
P1=sp.expand(Phi.subs(l,1).subs(p,1-x)); assert sp.expand(P1-(x*(x-sp.Rational(1,5))-2*x*d-sp.Rational(2,5)*d+d**2))==0
assert sp.expand((sp.Rational(2,5)*x*d-2*x*d-sp.Rational(2,5)*d+d**2)+d*(sp.Rational(2,5)+sp.Rational(8,5)*x-d))==0
g=lambda c:(5*c-2)/3
assert g(Fr(2,3))==Fr(4,9)
m=min(g(max(q,2-2*q))*q for q in [Fr(i,6000) for i in range(3000,6001)]); assert m==Fr(8,27); print("min g*pi",m)
xi=Fr(5,2)*Fr(8,27); assert xi==Fr(20,27); print("2xi(1-xi)",2*xi*(1-xi),float(2*xi*(1-xi)),"g",4/9)
# grid: case (b) of Lemma 7 with gamma=0: all (lam,pi,delta,omega) satisfying F1,F2,F3 and Turan, omega>=3
pts=set()
for il in range(401,601):
    lam=Fr(il,600)
    for ip in range(300,il):
        pi=Fr(ip,600)
        if pi<1-lam/2: continue
        tau=lam-pi; sig=lam-Fr(2,5)
        if tau<Fr(1,20): continue
        for idl in range(0,int(tau*600)+1,3):
            de=Fr(idl,600); r=(tau-de)/sig
            den=2-2*pi-de; om=int((2-pi-de)/den) # largest r allowed by F3
            if om>=3 and r>=Fr(1,om): pts.add((lam,pi,de,om))
print("omega>=3 survivors",[tuple(map(str,t)) for t in pts])
assert all(q[1]==Fr(4,5) and q[2]==0 for q in pts)

# ---- small exhaustive / random tests ----
def trifree_max(N,rng,dens):
    G=nx.Graph(); G.add_nodes_from(range(N)); E=list(itertools.combinations(range(N),2)); rng.shuffle(E)
    for u,v in E[:int(dens*len(E))]:
        if not set(G[u])&set(G[v]): G.add_edge(u,v)
    return G
def embeds(H,J):
    """H subgraph (not nec. induced) of complement of J: backtracking"""
    N=J.number_of_nodes(); blue={v:set(range(N))-{v}-set(J[v]) for v in range(N)}
    order=sorted(H, key=lambda v:-H.degree(v)); 
    # connected-ish order
    done=[order[0]]; rest=set(order[1:])
    while rest:
        b=max(rest,key=lambda v:(sum(w in done for w in H[v]),H.degree(v))); done.append(b); rest.remove(b)
    f={}
    def rec(i,used):
        if i==len(done): return True
        v=done[i]; c=set(range(N))-used
        for w in H[v]:
            if w in f: c&=blue[f[w]]
        for y in c:
            f[v]=y
            if rec(i+1,used|{y}): return True
            del f[v]
        return False
    return rec(0,set())
def reductions(G):
    m=G.number_of_nodes()
    for v in G:
        if G.degree(v)==1: H=G.copy(); H.remove_node(v); yield 'a',H
    for a,b in G.edges():
        if G.degree(a)==2 and G.degree(b)==2:
            u=next(w for w in G[a] if w!=b); w=next(z for z in G[b] if z!=a)
            H=G.copy()
            if u==w:
                if m>=4: H.remove_nodes_from([a,b]); yield 'c',H
            else:
                H.remove_node(a); H.add_edge(u,b); yield 'b',H
rng=random.Random(1); cnt={'a':0,'b':0,'c':0}; non=0
from networkx.generators.atlas import graph_atlas_g
graphs=[nx.convert_node_labels_to_integers(G) for G in graph_atlas_g() if G.number_of_nodes()>=2 and nx.is_connected(G)]
graphs=[G for G in graphs if G.number_of_nodes()<=6]
# structured hosts: blow-ups of C5, bipartite, perturbed; random maximal triangle-free
def hosts(N):
    for k in range(60): yield trifree_max(N,rng,rng.choice([.3,.6,1,1]))
    for _ in range(40):
        part=[rng.randrange(5) for _ in range(N)]
        J=nx.Graph(); J.add_nodes_from(range(N)); J.add_edges_from((i,j) for i in range(N) for j in range(i) if (part[i]-part[j])%5 in(1,4) and rng.random()<rng.choice([1,.9]))
        yield J
    for a in range(1,N):
        J=nx.complete_bipartite_graph(a,N-a); yield J
for n in range(3,7):
    hs=list(hosts(2*n-1))
    for G in graphs:
        if G.number_of_nodes()>n: continue
        reds=list(reductions(G))
        if not reds: continue
        for J in hs:
            if embeds(G,J): continue
            non+=1
            for t,H in reds:
                cnt[t]+=1
                assert not embeds(H,J),(n,t,list(G.edges()),list(J.edges()))
print("Lemma 1: nonembedding pairs",non,"reductions tested",cnt)
c2=0
for G in graphs:
    m,q=G.number_of_nodes(),G.number_of_edges(); N=m+2*q
    if N>14: continue
    for _ in range(20):
        assert embeds(G,trifree_max(N,rng,1)); c2+=1
print("Lemma 2 tests",c2)
