# /// script
# dependencies = ["networkx"]
# ///
"""Referee tests: Lemma 1 at n=7 on low-independence hosts; Lemma 4 martingale differences; display (6); section 3 at gamma=0."""
import random, subprocess, itertools, networkx as nx, importlib.util, sys
from fractions import Fraction as Fr
from math import comb
src=open(__file__.replace('ref1_more','ref1_lemma1')).read().split("n=int(sys.argv[1])")[0]; exec(src)
rng=random.Random(7)
# 1. Lemma 1, n=7, N=13
N=13; full=(1<<N)-1
def tomask(J): return [full&~(1<<v)&~sum(1<<w for w in J[v]) for v in range(N)]
hosts={}
C=nx.circulant_graph(13,[1,5]); base=[C]
for _ in range(60):
    J=C.copy(); J.remove_edges_from(rng.sample(list(J.edges()),rng.choice([1,2,3,5])))
    E=list(itertools.combinations(range(N),2)); rng.shuffle(E)
    for u,v in E:
        if not J.has_edge(u,v) and not set(J[u])&set(J[v]) and rng.random()<.7: J.add_edge(u,v)
    base.append(J)
for _ in range(400):
    J=nx.empty_graph(N); E=list(itertools.combinations(range(N),2)); rng.shuffle(E)
    for u,v in E:
        if not set(J[u])&set(J[v]): J.add_edge(u,v)
    base.append(J)
for J in base:
    b=tomask(J)
    if alpha_lt(b,N,7): hosts[tuple(b)]=1
hosts=[list(b) for b in hosts]; print("n=7 hosts",len(hosts))
cnt={}
for m in range(4,8):
    for line in subprocess.run(['geng','-cq',str(m)],capture_output=True).stdout.split():
        G=nx.from_graph6_bytes(line); reds=[r for r in reductions(G)]
        if not reds: continue
        seen=[]
        for t,H in reds:
            if not any(t==t2 and nx.is_isomorphic(H,H2) for t2,H2 in seen): seen.append((t,H))
        for b in hosts:
            if embeds(G,b,N): continue
            for t,H in seen:
                cnt[(m,t)]=cnt.get((m,t),0)+1; assert not embeds(H,b,N),(line,t)
print("Lemma 1 n=7 consistent:",cnt)
# 2. Lemma 4: exact martingale differences on small cores
worst=0
for trial in range(40):
    h=5; usz=rng.choice([5,6]); pairs=[tuple(rng.sample(range(h),2)) for _ in range(rng.randrange(3,8))]
    good={frozenset(e) for e in itertools.combinations(range(usz),2) if rng.random()<.5}
    K=max(sum(b in q for q in pairs) for b in range(h))
    Y=lambda f: sum(frozenset((f[a],f[b])) in good for a,b in pairs)
    allf=list(itertools.permutations(range(usz),h)); val={f:Y(f) for f in allf}
    assert Fr(sum(val.values()),len(allf))==Fr(len(pairs)*len(good),comb(usz,2))
    E={}
    for i in range(h+1):
        acc={}
        for f in allf: a=acc.setdefault(f[:i],[0,0]); a[0]+=val[f]; a[1]+=1
        E[i]={k:Fr(a[0],a[1]) for k,a in acc.items()}
    for i in range(h):
        for f in allf: worst=max(worst,abs(E[i+1][f[:i+1]]-E[i][f[:i]])/K)
print("Lemma 4: mean formula exact; max |difference|/K =",float(worst),"(claimed <= 2)")
# 3. display (6): max matching < t gives a cover (C,D) with |C|+|D|<=t-1 and all v outside C having N(v) in D
for _ in range(500):
    a,b=rng.randrange(1,8),rng.randrange(1,8); B=nx.Graph(); B.add_nodes_from(('s',i) for i in range(a)); B.add_nodes_from(('o',i) for i in range(b))
    B.add_edges_from((('s',i),('o',j)) for i in range(a) for j in range(b) if rng.random()<.3)
    M=nx.bipartite.maximum_matching(B,top_nodes=[('s',i) for i in range(a)]); t=len(M)//2+1
    cov=nx.bipartite.to_vertex_cover(B,M,top_nodes=[('s',i) for i in range(a)]); D={c for c in cov if c[0]=='o'}
    assert len(cov)==t-1 and sum(not set(B[('s',i)])<=D for i in range(a))<=t-1-len(D)
print("display (6): 500 random bipartite graphs ok")
# 4. section 3, case (a), gamma=0: margin of the final contradiction and of the independence step
Q=300; marg=1; ind=10
for il in range(2*Q//3+1,Q+1):
    lam=Fr(il,Q); sig=lam-Fr(2,5)
    for ip in range(Q//2,il):
        pi=Fr(ip,Q)
        if pi<1-lam/2: continue
        tau=lam-pi; lo=max(Fr(0),2-3*pi); hi=min(tau,tau-sig/2)
        if lo>hi: continue
        dens=1-(tau-lo)/sig; assert dens>=max(Fr(4,9),(5*max(pi,2-2*pi)-2)/3)
        xi=dens*pi/Fr(2,5); ind=min(ind,4-(5*pi+2*hi))
        if xi>=1: continue
        assert xi>=Fr(20,27); marg=min(marg,dens-2*xi*(1-xi))
print("case (a): min(dens lower - upper) =",float(marg)," min slack in independence step =",float(ind))
