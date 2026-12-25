# /// script
# dependencies = ["networkx"]
# ///
"""Exhaustive referee test of Lemma 1 on tight hosts: for host order N=2n-1 and every G' on m<=n vertices,
if some reduction H' of G' embeds then G' embeds. Hosts: all triangle-free graphs on N vertices with independence number < m
(the other hosts contain G' trivially). Works on complements with bitmasks."""
import subprocess, itertools, sys, networkx as nx
def embeds(H,blue,N):
    order=[max(H,key=H.degree)]; rest=set(H)-set(order)
    while rest:
        b=max(rest,key=lambda v:(sum(w in order for w in H[v]),H.degree(v))); order.append(b); rest.remove(b)
    prev=[[order.index(w) for w in H[v] if w in order[:i]] for i,v in enumerate(order)]
    img=[0]*len(order); full=(1<<N)-1
    def rec(i,free):
        if i==len(order): return True
        c=free
        for q in prev[i]: c&=blue[img[q]]
        while c:
            b=c&-c; c^=b; img[i]=b.bit_length()-1
            if rec(i+1,free^b): return True
        return False
    return rec(0,full)
def reductions(G):
    m=len(G)
    for v in G:
        if G.degree(v)==1: H=G.copy(); H.remove_node(v); yield 'a',H
    for a,b in G.edges():
        if G.degree(a)==2==G.degree(b):
            u=next(w for w in G[a] if w!=b); w=next(z for z in G[b] if z!=a); H=G.copy()
            if u==w:
                if m>=4: H.remove_nodes_from([a,b]); yield 'c',H
            else: H.remove_node(a); H.add_edge(u,b); yield 'b',H
def alpha_lt(blue,N,m):
    def rec(c,k):
        if k==0: return False
        while c:
            if bin(c).count('1')<k: return True
            b=c&-c; c^=b
            if not rec(c&blue[b.bit_length()-1],k-1): return False
        return True
    return rec((1<<N)-1,m)
n=int(sys.argv[1]); N=2*n-1; maxdeg=n-1
hosts=[]
P=subprocess.Popen(['geng','-tq',f'-D{maxdeg}',str(N)]+sys.argv[2:],stdout=subprocess.PIPE)
for line in P.stdout:
    J=nx.from_graph6_bytes(line.strip()); full=(1<<N)-1
    blue=[full&~(1<<v)&~sum(1<<w for w in J[v]) for v in range(N)]
    if alpha_lt(blue,N,n): hosts.append(blue)
print("n",n,"hosts with alpha<n:",len(hosts),flush=True)
cnt={}; 
for m in range(3,n+1):
    for line in subprocess.run(['geng','-cq',str(m)],capture_output=True).stdout.split():
        G=nx.from_graph6_bytes(line); reds=list(reductions(G))
        if not reds: continue
        seen=[]; 
        for t,H in reds:
            if not any(t==t2 and nx.is_isomorphic(H,H2) for t2,H2 in seen): seen.append((t,H))
        for blue in hosts:
            if embeds(G,blue,N): continue
            for t,H in seen:
                cnt[(m,t)]=cnt.get((m,t),0)+1
                assert not embeds(H,blue,N),(line,t,blue)
print("nonembedding (G',J) pairs with reduction tested, all consistent:",cnt)
