# Erdős problem 1182: connected graphs with at most (6/5 + c)n edges are K₃-good

This is the working text from which the Lean formalization was made, and the Lean sources refer
to its lemma and display numbers. The version to read is the paper,
[`paper/erdos-1182.pdf`](paper/erdos-1182.pdf), which uses the same numbers.

Status: checked by one AI referee, verdict "confirmed" (`referee/1182-proof1.json`), and
formalized in Lean without hypotheses (`Erdos1182.main`, see `README.md`). No human has
refereed it. This is a partial result on a refinement of problem 1182 (the constant in
`F(n) = Θ(n)`); it is not a resolution of the problem. It is not the strongest bound that has
been announced: a manuscript made public on 27 December 2026, after this text was written, states
`F(n) ≥ ⌊5n/4⌋` for large `n` (github.com/palmentropyc/erdos-1182; neither refereed by a human
nor formalized).

## Statement

For a connected graph `G` on `n` vertices one has `R(K_3, G) ≥ 2n − 1`; call `G`
*good* when equality holds. `F(n)` is the largest `q` such that every connected
graph with `n` vertices and at most `q` edges is good.

**Theorem.** There are absolute constants `c > 0` and `n_0` such that every
connected graph with `n ≥ n_0` vertices and at most `(6/5 + c) n` edges is good.
Hence `F(n) ≥ ⌊(6/5 + c) n⌋` for `n ≥ n_0`.

Lower bounds by others: `(17n+1)/15` for `n ≥ 4` (Burr, Erdős, Faudree, Rousseau,
Schelp, Ars Combin. 10 (1980), Theorem 1(a), [BEFRS]); `n + ⌊(n−1)/6⌋` for
`n ≥ 4` (P. Kataria, unrefereed preprint, version 2, 4 December 2026,
github.com/Sovi11/erdos-1182, [K]); `43 F(n) ≥ 51n − 46` for `n ≥ 4` (K. Takeyama,
Lean, unrefereed, Zenodo 10.5281/zenodo.24808740, 4 December 2026); and, later than this
text, the claim `⌊5n/4⌋` for large `n` mentioned above. None of these is used here. The
placement of `B` in a maximum independent set of the red graph, with averaging and a matching
of the vertices of degree two, already occurs in Takeyama's proof. The constants `c`, `n_0`
are not computed.

## Conventions

`n` is large, `N = 2n − 1`, and `J` is a triangle-free graph on `N` vertices
(the red graph). "`H` embeds" means that the complement of `J` contains a copy
of `H`; a *blue* pair is a pair of distinct vertices not adjacent in `J`.

`γ > 0` is a small absolute constant, fixed at the end. `O(γ)` denotes a
quantity of absolute value at most `Cγ` with an absolute constant `C`; all
statements are for `n ≥ n_0(γ)`, so terms `O(1/n)` are absorbed. Finitely many
strict numerical inequalities are used, so a suitable `γ` exists.

Since `J` is triangle-free, neighbourhoods in `J` are independent. So if `p` is
the independence number of `J`, every degree in `J` is at most `p`.

Suppose for a contradiction that `G` is connected with `n` vertices, at most
`n + k_0` edges, `k_0 = (1/5 + γ) n`, and that `G` does not embed for some
triangle-free `J` on `2n − 1` vertices. The theorem follows with `c = γ`.

## 1. Reduction to a core

The *excess* of a connected graph is (edges) − (vertices). A *suspended path of
length three* is a path `u v₁ v₂ w` on four distinct vertices with `v₁, v₂` of
degree two. A *pendant triangle* is a triangle `u a b` with `a, b` of degree two.

**Lemma 1.** Let `G'` be a connected graph with `m ≤ n` vertices that does not
embed. Then `H'` does not embed in each of these cases:
(a) `H' = G' − x`, where `x` has degree one;
(b) `H'` arises from `G'` by replacing a suspended path `u v₁ v₂ w` by `u v w`;
(c) `H' = G' − {a, b}`, where `u a b` is a pendant triangle and `m ≥ 4`.

(a) and (b) are [BEFRS, Lemma 1.3]; (c) is [K, Lemma 4]. Proofs are included
because we use them for all `m ≤ n` with the fixed host order `2n − 1`.

*Proof.* `G'` does not embed, so `J` has no independent set of size `m`, and all
degrees in `J` are at most `m − 1`. Suppose `H'` embeds; write `u, v, w, …` also
for the images, and let `X` be the set of vertices outside the copy of `H'`.

(a) `|X| = 2n − 1 − (m − 1) ≥ m`. The image of the neighbour of `x` has degree
at most `m − 1` in `J`, so some vertex of `X` is blue to it. Then `G'` embeds.

(b) `m ≥ 4` and `|X| = 2n − m ≥ m`. Let `X_R, X_B` be the red and blue
neighbours of `v` in `X`. If some `x ∈ X_B` is blue to `u`, then `u x v w` is a
blue path and `G'` embeds (`v₁ ↦ x`, `v₂ ↦ v`). So `X_B` is completely red to
`u`, and in the same way to `w`. Thus `X_R` and `X_B` are independent in `J`.
As `|X| ≥ m`, `X` is not independent, so there is a red edge between `X_R` and
`X_B`. If `x ∈ X_R` has a red neighbour in `X_B`, then `x` is blue to `u` and to
`w` (no red triangle). Two such vertices `x, x'` would be blue to each other,
and `u x x' w` would give an embedding of `G'`. So exactly one `x_0 ∈ X_R` has
red neighbours in `X_B`, and `Q = X − x_0` is independent in `J`. Hence
`|Q| ≤ m − 1`, so `|Q| = m − 1 ≥ 3`. In `Q`, `x_0` is blue to all of
`X_R − x_0` and `v` is blue to all of `X_B`, so one of `x_0, v` is blue to at
least two vertices of `Q`. Put `v₁` on that vertex, the two neighbours of `v₁`
on two blue neighbours in `Q`, and the rest of `G'` on the rest of `Q`. So `G'`
embeds, a contradiction.

(c) `|X| = 2n − 1 − (m − 2) ≥ m + 1`. Let `X_R, X_B` be the red and blue
neighbours of `u` in `X`. A blue pair inside `X_B` gives an embedding of `G'`.
So `X_B` is a red clique, `|X_B| ≤ 2`, and `|X_R| ≥ m − 1`. As `X_R` is
independent in `J`, `|X_R| = m − 1` and `X_B = {y₁, y₂}` with `y₁y₂` red. If
some `y_i` is blue to two vertices `r, r'` of `X_R`, embed `G' − a` in `X_R`
with `u ↦ r`, `b ↦ r'`, and put `a` on `y_i`. Otherwise each `y_i` is red to at
least `m − 2` of the `m − 1` vertices of `X_R`; as `2(m − 2) > m − 1`, some
`r ∈ X_R` is red to both, and `r y₁ y₂` is a red triangle. ∎

Apply (a), (b), (c) to `G` as long as possible ((c) only when the order is at
least 4). The graph stays connected; (a) and (b) keep the excess and (c) lowers
it by one. Let `H` be the last graph. It does not embed, has `ℓ ≤ n` vertices
and excess `k ≤ k_0`.

* If `k = −1`, `H` is a tree with no vertex of degree one, so a single vertex,
  which embeds.
* If `k = 0`, `H` is a cycle with no suspended path of length three, so a
  triangle, which embeds because `R(3,3) = 6 ≤ 2n − 1`.

So `k ≥ 1`. Then `ℓ ≥ 4`, the minimum degree of `H` is at least two, and `H`
has no pendant triangle and no suspended path of length three. Let `S` be the
set of vertices of degree two, `B` the set of the other vertices, `s = |S|`,
`h = |B|`, so `ℓ = h + s`.

**S is independent in H.** Let `x, y ∈ S` be adjacent, `x'` the other neighbour
of `x`, `y'` the other neighbour of `y`. If `x' = y'` then `x' x y` is a pendant
triangle. If `x' ≠ y'` then `x' x y y'` is a suspended path of length three.
Both are excluded.

So each `v ∈ S` has two distinct neighbours `v⁽¹⁾, v⁽²⁾`, both in `B`. Also:

* `Σ_{b∈B} (deg b − 2) = 2k`, so `h ≤ 2k ≤ (2/5 + 2γ) n`;            (1)
* `2s ≤ Σ_{b∈B} deg b = 2k + 2h`, so `s ≤ h + k` and `h ≥ (ℓ − k)/2`.  (2)

Let `p` be the independence number of `J` and `P` an independent set of `J` of
size `p`. As `H` does not embed, `p ≤ ℓ − 1`.

**Lemma 2** ([BEFRS, Lemma 1.2]). If `M` is a graph with `m` vertices and `q`
edges and `J` is a triangle-free graph with at least `m + 2q` vertices, then `M`
embeds.

*Proof.* Induction on `m`; `m = 1` is clear. Let `x` have minimum degree
`d ≤ 2q/m`. Then `M − x` embeds. If some degree in `J` is at least `m`, `M`
embeds in an independent set. Otherwise there are at least
`m + 2q − (m − 1) = 2q + 1` vertices outside the copy of `M − x`, and at most
`d(m − 1) ≤ 2q` of them are red to an image of a neighbour of `x`. ∎

**Lemma 3.** `2p ≥ 2n − ℓ`.

*Proof.* Suppose `2p ≤ 2n − ℓ − 1`. The graph `H[B]` has `h` vertices and
`ℓ + k − 2s = h + k − s` edges, and `h + 2(h + k − s) ≤ 3h + 2k ≤ 8k ≤ 2n − 1`.
So `H[B]` embeds by Lemma 2. Add the vertices of `S` one at a time. At each step
at most `ℓ − 1` vertices are used, so at least `2n − ℓ` are free, and at most
`2p < 2n − ℓ` of them are red to the images of `v⁽¹⁾` or `v⁽²⁾`. So `H` embeds,
a contradiction. ∎

Put `t = ℓ − p ≥ 1`. From now on normalise:

`λ = ℓ/n ≤ 1`, `π = p/n`, `τ = t/n = λ − π`.

By Lemma 3, `π ≥ 1 − λ/2 ≥ 1/2`; so `τ ≤ 3λ/2 − 1`, and `λ > 2/3` since `τ > 0`. (3)
By (1), `p > h`. By (2), `h ≥ n/5`.

**The set S'.** Put `K = ⌈1/γ⌉ + 1`. Call `b ∈ B` a *hub* if `deg b > K`, let
`h_1` be the number of hubs and `Σ` the sum of their degrees. Let `S'` be the
set of `v ∈ S` with no hub neighbour, `s' = |S'|`, `σ = s'/n`. By (1),
`(K − 1) h_1 ≤ 2k`, so `h_1 ≤ γn`, and the number of non-hubs is at most
`2k − (Σ − 2h_1)`. Hence

`s' ≥ s − Σ = ℓ − h − Σ ≥ ℓ − 2k − 3h_1`, so `σ ≥ λ − 2/5 − 5γ ≥ 1/4`.  (4)

(The last step uses `λ > 2/3` and that `γ` is small.)

## 2. Embeddings with B in P, and failure sets

Let `O = V(J) − P`, `|O| = 2n − 1 − p`. For `u ∈ P` let `A(u)` be the set of
vertices of `O` that are blue to `u`. Then `|O − A(u)| ≤ p`, so
`|A(u)| ≥ 2n − 1 − 2p`.                                               (5)

Let `φ : B → P` be an injection. Suppose there are `t` vertices of `S` and
distinct vertices `z_v ∈ O` for them with `z_v ∈ A(φ(v⁽¹⁾)) ∩ A(φ(v⁽²⁾))`. Put
those `t` vertices on the `z_v`, and the other `s − t = p − h` vertices of `S`
bijectively on `P − φ(B)`. As `P` is independent in `J` and `S` is independent in
`H`, this embeds `H`. So no such system exists. By König's theorem, applied to
the bipartite graph between `S` and `O` in which `v ~ z` when
`z ∈ A(φ(v⁽¹⁾)) ∩ A(φ(v⁽²⁾))`, there is a vertex cover with at most `t − 1`
vertices. Let `D` be its part in `O`. Then:

(6) `|D| ≤ t − 1`, and at most `t − 1 − |D|` vertices `v ∈ S` satisfy
`A(φ(v⁽¹⁾)) ∩ A(φ(v⁽²⁾)) ⊄ D`.

For `U ⊆ P` and `D ⊆ O` let `E(U, D)` be the graph on `U` in which distinct
`u, w` are adjacent when `|(A(u) ∩ A(w)) − D| < γn`. Its density `dens` is its
number of edges divided by `C(|U|, 2)`.

**Lemma 4 (random placement).** Let `U ⊆ P` with `|U| ≥ h` and let `j` be a fixed
integer. For `z = (z_1, …, z_j) ∈ O^j` let `g(z)` be the proportion of the pairs
`{u, w} ⊆ U` for which some `z_i` lies in `A(u) ∩ A(w)`. For `n ≥ n_0(γ, j)`
there is an injection `φ : B → U` such that for every `z ∈ O^j` the number
`Y(z)` of `v ∈ S'` for which some `z_i` lies in `A(φ(v⁽¹⁾)) ∩ A(φ(v⁽²⁾))`
satisfies `Y(z) ≥ s' g(z) − γn`.

*Proof.* Choose `φ` uniformly at random. For `v ∈ S'` the pair
`{φ(v⁽¹⁾), φ(v⁽²⁾)}` is a uniform random 2-subset of `U`, so `E Y(z) = s' g(z)`.
Reveal the values `φ(b)`, `b ∈ B`, one at a time. Given the earlier values, two
choices `c, c'` for the next value can be coupled by exchanging the roles of `c`
and `c'` afterwards; then `φ` changes on at most two elements of `B`. A change
at a hub does not matter for `Y(z)`, and a change at a non-hub affects at most
`K` elements of `S'`. So the martingale differences are at most `2K`, and the
Azuma–Hoeffding inequality gives
`P(Y(z) < s' g(z) − γn) ≤ exp(−γ²n²/(8hK²)) ≤ exp(−γ²n/(8K²))`. There are at most
`(2n)^j` choices of `z`. ∎

**Lemma 5 (failure sets).** Let `U ⊆ P`, `|U| ≥ h`. There is `D ⊆ O` with
`|D| ≤ t − 1` such that, with `δ = |D|/n` and `E = E(U, D)`,

(F1) `1 − dens(E) ≤ (τ − δ)/σ + O(γ)`;
(F2) `E` has an edge, and `δ ≥ 2 − 3π − O(γ)`;
(F3) if `E` has a clique with `r` vertices, then
`r(2 − 2π − δ) ≤ 2 − π − δ + r²γ`.

*Proof.* Let `j = ⌈(2/γ) ln(1/γ)⌉`, take `φ` from Lemma 4 and `D` from (6). The
set `O − D` is not empty, since `|O| − |D| ≥ 2n − 1 − p − (t − 1) = 2n − ℓ`. Pick
`z_1, …, z_j` independently and uniformly from `O − D`. If `{u, w} ⊆ U` is not an
edge of `E`, then the probability that no `z_i` lies in `A(u) ∩ A(w)` is at most
`(1 − γn/|O|)^j ≤ (1 − γ/2)^j ≤ γ`. So for some choice `z ∈ (O − D)^j` we have
`g(z) ≥ (1 − γ)(1 − dens(E))`. Every `v` counted by `Y(z)` satisfies
`A(φ(v⁽¹⁾)) ∩ A(φ(v⁽²⁾)) ⊄ D`. By (6) and Lemma 4,

`t − 1 − |D| ≥ Y(z) ≥ (1 − γ)(1 − dens(E)) s' − γn`.

Divide by `(1 − γ)s'` and use `σ ≥ 1/4` to get (F1).

(F2) If `E` has no edge, then (F1) gives `1 ≤ τ/σ + O(γ)`. By (3) and (4),
`τ ≤ 3λ/2 − 1 ≤ (5/6)(λ − 2/5)` (the last inequality says `λ ≤ 1`), so
`τ/σ ≤ 5/6 + O(γ)`, a contradiction. If `uw` is an edge, then by (5)
`|O| − 2p ≤ |A(u) ∩ A(w)| < |D| + γn`.

(F3) Let `u_1, …, u_r` be a clique. The sets `A(u_i) − D` lie in `O − D`, have at
least `|O| − |D| − p` elements, and pairwise meet in fewer than `γn` elements. So
`r(|O| − |D| − p) ≤ |O| − |D| + C(r, 2) γn`. Divide by `n`. ∎

**Lemma 6.** `τ ≥ 1/20`.

*Proof.* Let `Z` be the set of `z ∈ O` that are red to more than `p/2` vertices of
`P`. Two vertices of `Z` have a common red neighbour in `P`, so they are not
adjacent in `J`. Thus `Z` is independent, `|Z| ≤ p`, and
`|O − Z| ≥ 2n − 1 − 2p ≥ 2t − 1 ≥ t`, because `p = ℓ − t ≤ n − t`. Take `φ` from
Lemma 4 with `U = P`, `j = 1`, and `D` from (6). As `|D| < t`, there is
`z ∈ O − Z − D`. At least `p/2` vertices of `P` are blue to `z`, so
`g(z) ≥ (1/4)(p − 2)/(p − 1)`, and by (6)
`t − 1 ≥ Y(z) ≥ s'/4 − O(1) − γn ≥ n/16 − O(1) − γn > n/20`. ∎

**Lemma 7 (dichotomy).** Let `U ⊆ P`, `|U| ≥ h`, and let `D, δ, E` be as in
Lemma 5. Let `ω` be the clique number of `E`. Then one of the following holds.

(a) `ω = 2` and `δ ≤ λ − π − σ/2 + O(γ)`; in particular
`π + δ ≤ λ/2 + 1/5 + O(γ) ≤ 7/10 + O(γ)`.
(b) `ω ≥ 3`, `δ ≤ O(γ)` and `|π − 4/5| ≤ O(γ)`.

*Proof.* By (F2), `ω ≥ 2`. Since `δ ≤ τ` and `λ ≤ 1`, Lemma 6 gives
`2 − 2π − δ ≥ 2 − π − λ ≥ 1 − π ≥ τ ≥ 1/20`. So (F3) with `r = 40` would say
`2 ≤ 3/2 + 1600γ`, which is false; hence `ω < 40`. By Turán's theorem
`dens(E) ≤ (1 − 1/ω)|U|/(|U| − 1)`, and `|U| ≥ h ≥ n/5`, so (F1) gives

`1/ω ≤ (τ − δ)/σ + O(γ)`.                                              (7)

If `ω = 2`, then `δ ≤ τ − σ/2 + O(γ)`, and (4) gives (a).

Let `ω ≥ 3` and put `x = 1 − π`, so `x ≥ τ ≥ 1/20` and `0 ≤ δ ≤ τ ≤ x`. (F3) with
`r = 3` gives `4 − 5π − 2δ ≤ 9γ`, that is

`x ≤ 1/5 + 2δ/5 + O(γ)`.                                               (8)

(F3) with `r = ω < 40`, together with (7) and `2 − π − δ ≥ 2 − λ ≥ 1`, gives
`(τ − δ)/σ ≥ (2 − 2π − δ)/(2 − π − δ) − O(γ)`. With (4) and `τ = λ − π`,

`Φ(λ) := (λ − π − δ)(2 − π − δ) − (λ − 2/5)(2 − 2π − δ) ≥ −O(γ)`.

The derivative of `Φ` in `λ` is `π > 0`, so `Φ(1) ≥ −O(γ)`. Here

`Φ(1) = (x − δ)(1 + x − δ) − (3/5)(2x − δ) = x(x − 1/5) − 2xδ − (2/5)δ + δ²`.

By (8), `x(x − 1/5) ≤ (2/5)xδ + O(γ)`, so
`Φ(1) ≤ −δ(2/5 + (8/5)x − δ) + O(γ) ≤ −(2/5)δ + O(γ)`, where the last step uses
`δ ≤ x`. Hence `δ ≤ O(γ)`. Then `x(x − 1/5) ≥ −O(γ)` with `x ≥ 1/20` gives
`x ≥ 1/5 − O(γ)`, and (8) gives `x ≤ 1/5 + O(γ)`. ∎

## 3. The contradiction

Apply Lemma 5 with `U = P`; let `D_1, δ_1, E_1` be the result. Let `v ∈ P` be a
vertex of maximum degree in `E_1` and `X` its neighbourhood in `E_1`. Then

`|X| ≥ dens(E_1)(p − 1) ≥ (1 − (τ − δ_1)/σ − O(γ)) p`.                 (9)

For `u ∈ X` the set `(A(u) ∩ A(v)) − D_1` has fewer than `γn` elements. So all
but fewer than `γn` elements of `A(u)` lie in

`T := (O − A(v)) ∪ D_1`, and `|T| ≤ p + |D_1|`.                        (10)

**Case (b) for `E_1`.** Here `π = 4/5 + O(γ)` and `δ_1 = O(γ)`. As
`(λ − 4/5)/(λ − 2/5) ≤ 1/3` for `λ ≤ 1`, we have `(τ − δ_1)/σ ≤ 1/3 + O(γ)`, and
(9) gives `|X| ≥ (8/15 − O(γ)) n > (2/5 + 2γ)n ≥ h`. Apply Lemma 5 with `U = X`;
let `D_2, δ_2, E_2` be the result. Since `π > 7/10 + O(γ)`, Lemma 7 gives case (b)
for `E_2`: there is a triangle `u_1u_2u_3` in `E_2` and `δ_2 = O(γ)`. The three
sets `(A(u_i) ∩ T) − D_2` pairwise meet in fewer than `γn` elements, and by (5)
and (10) each has at least `2n − 1 − 2p − |D_2| − γn` elements. So
`3(2 − 2π − δ_2) ≤ π + δ_1 + O(γ)`, that is `6/5 ≤ 4/5 + O(γ)`, a contradiction.

**Case (a) for `E_1`.** Now `π + δ_1 ≤ 7/10 + O(γ)`. In particular
`π ≤ 7/10 + O(γ)`, so for every `U` case (b) of Lemma 7 is excluded.

If `|X| ≥ h` let `U ⊆ X` be any set of size `h`; otherwise let `U` be any set with
`X ⊆ U ⊆ P` and `|U| = h`. Apply Lemma 5 with this `U`; let `D_2, δ_2, E_2` be the
result. By Lemma 7, `E_2` has clique number 2 and `π + δ_2 ≤ 7/10 + O(γ)`.

*`X ∩ U` is independent in `E_2`.* Let `u, w ∈ X ∩ U` be adjacent in `E_2`. By
(10), `|A(u) ∪ A(w)| ≤ p + |D_1| + 2γn`, and `|A(u) ∩ A(w)| < |D_2| + γn`. With
(5), `2(2 − 2π) ≤ π + δ_1 + δ_2 + O(γ)`, so
`4 ≤ 3π + (π + δ_1) + (π + δ_2) + O(γ) ≤ 21/10 + 14/10 + O(γ)`, which is false.

If `|X| ≥ h`, then `E_2` has no edge, contrary to (F2). So `|X| < h`. Put
`ξ = |X|/h < 1`.

*Bound for `1 − dens(E_i)`.* By (F1) and (F2), for `i = 1, 2`,
`1 − dens(E_i) ≤ (λ − c)/σ + O(γ)` with `c = max(π, 2 − 2π) ≥ 2/3`. Since
`c > 2/5`, `(λ − c)/(λ − 2/5)` is increasing in `λ ≤ 1`. So

`dens(E_i) ≥ g − O(γ)`, `g = 1 − (5/3)(1 − c) = (5c − 2)/3 ≥ 4/9`.        (11)

*Bound for `ξ`.* By (9), (11) and (1), `ξ ≥ gπ/(2/5) − O(γ) = (5/2) gπ − O(γ)`.
We claim `gπ ≥ 8/27`. If `π ≥ 2/3`, then `c = π` and `gπ ≥ (4/9)(2/3)`. If
`1/2 ≤ π ≤ 2/3`, then `gπ = (8π − 10π²)/3` is concave in `π`, with values `1/2` at
`π = 1/2` and `8/27` at `π = 2/3`. So `ξ ≥ 20/27 − O(γ) > 1/2`.

*End.* `E_2` is triangle-free. Let `a ≥ |X|` be its independence number. Its
degrees are at most `a`, and every edge meets the complement of a maximum
independent set, so `E_2` has at most `a(h − a) ≤ |X|(h − |X|)` edges, because
`a ≥ |X| ≥ h/2`. Therefore

`dens(E_2) ≤ 2ξ(1 − ξ) + O(1/n) ≤ 2 · (20/27)(7/27) + O(γ) = 280/729 + O(γ) < 0.385`,

while (11) gives `dens(E_2) ≥ 4/9 − O(γ) > 0.444 − O(γ)`. This is a contradiction
for small `γ`. ∎

## Remarks (not part of the proof)

* External results used, all standard: König's theorem on bipartite matchings and
  vertex covers, Turán's theorem (both in R. Diestel, Graph Theory, chapters 2
  and 7), and the Azuma–Hoeffding inequality (N. Alon and J. Spencer, The
  Probabilistic Method, chapter 7). These three references are cited from memory;
  the books were not opened for this note. Lemmas 1(a), 1(b), 2 are from [BEFRS];
  Lemma 1(c) is from [K]; proofs are given above. Sidorenko's bound
  `R(K_3, H) ≤ 2e(H) + 1`, used in [K], is not needed.
* The argument does not use the bound `ℓ ≤ 5k` for the order of the core, which
  is what limits the route described in [K, Remark 8].
* `HEURISTIC`: write `ε = k/n`. On a grid with `γ = 0` (`scripts/param_scan.py`), the
  limiting inequalities of this two-step argument exclude every grid point for
  the tested values `ε ≤ 0.2075`, and leave one for `ε = 0.2085`, at `λ = 1`,
  `π = 2/3`, `δ_1 = δ_2 = 0`. At that point the condition is
  `2ξ(1 − ξ) < g` with `g = 1 − 1/(3(1 − 2ε))` and `ξ = g/(3ε)`; the two sides
  agree at `ε ≈ 0.2079`. Beyond that, a uniformly random placement of `B` in `U` is not
  enough; one would have to use partitions of the core with few crossing edges.
