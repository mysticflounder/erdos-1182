# Erdős Problem #1182: connected graphs with n vertices and at most (6/5 + c)n edges are K₃-good for large n

Problem page: https://www.erdosproblems.com/1182

We prove $F(n) \ge \lfloor (6/5 + c)\,n \rfloor$ for an absolute constant $c > 0$ and all large $n$,
where $F(n)$ is defined below. The proof is written out in [`proof.md`](proof.md) and formalized in
Lean 4 without additional hypotheses. This improves the constant in a lower bound. It does not
determine $F(n)$ asymptotically.

## The problem

For a graph $G$, let $R(K_3, G)$ be the least $N$ such that every red/blue colouring of the edges of
the complete graph on $N$ vertices contains a red triangle or a blue copy of $G$. Every connected
graph $G$ on $n$ vertices has $R(K_3, G) \ge 2n - 1$. Call $G$ *good* if equality holds.

- $f(n)$ is the largest number of edges of a good connected graph on $n$ vertices.
- $F(n)$ is the largest integer such that every connected graph with $n$ vertices and at most $F(n)$
  edges is good.

Burr, Erdős, Faudree, Rousseau and Schelp asked for estimates of $f(n)$ and $F(n)$, and in particular
whether $F(n)/n \to \infty$.

## Result

**Theorem.** There are absolute constants $c > 0$ and $n_0$ such that every connected graph $G$ with
$n \ge n_0$ vertices and at most $(6/5 + c)\,n$ edges satisfies $R(K_3, G) = 2n - 1$. Hence
$F(n) \ge \lfloor (6/5 + c)\,n \rfloor$ for $n \ge n_0$.

The constants $c$ and $n_0$ are not computed.

## What is new and earlier work

**Lower bounds for F(n).** We found no earlier complete proof of a bound with slope $6/5$ or more.

| Bound | Source | Status |
|---|---|---|
| $F(n) \ge (17n+1)/15$ for $n \ge 4$ | Burr, Erdős, Faudree, Rousseau, Schelp 1980 [1], Theorem 1(a) | refereed; see the remark below |
| $F(n) \ge \lfloor (1 + 1/324)\,n \rfloor$ for $n \ge 17$ | the case $k = 3$ of Fan and Lin 2025 [2], Theorem 1.5 (our deduction) | arXiv |
| $F(n) \ge n + \lfloor (n-1)/6 \rfloor$ for $n \ge 4$ | Kataria 2026 [3] (claimed 2026-09-29; version 2 dated 2026-12-04) | unrefereed |
| $43\,F(n) \ge 51n - 46$ for $n \ge 4$, slope $51/43 \approx 1.186$ | sntntHb, December 2026 [4] | Lean, unrefereed |
| $F(n) \ge \lfloor (6/5 + c)\,n \rfloor$ for large $n$ | this repository, December 2026 | Lean; no human review |

**What is ours.** The bound with slope $6/5 + c$, and the argument that reaches it: a random placement
of the vertices of degree at least three into a maximum independent set of the red graph, "failure
sets" that record why the embedding cannot be completed, and a second placement into a large
neighbourhood of the resulting dense graph (Sections 2 and 3 of `proof.md`).

**What we took from others.** The reduction to a core and the greedy embedding (Lemmas 1(a), 1(b)
and 2) are from [1]. The removal of pendant triangles (Lemma 1(c)) is from [3]. Kataria remarks that
the route of [3] cannot pass $6n/5$.

**Remark on [1].** Lemma 1.4 of [1] fails for two triangles joined by an edge. Removing pendant
triangles repairs its use, as Kataria shows in version 2 of [3], and the bound $(17n+1)/15$ stands.
Our proof does not use that lemma.

**What was known about the questions of the problem.**

- $F(n)/n$ does not tend to infinity, so $F(n) = \Theta(n)$. Brandt [5] states $F(n) < 84n$ for large
  $n$ (preprint, 1996). Nikiforov and Rousseau [6] prove that for large $n$ almost all connected
  100-regular graphs are not good (Theorem 5.1), which gives $F(n) < 50n$.
- Smaller upper bounds for large $n$ are claimed in unrefereed work of 2026: $5.03n$ in [3], and
  $5n - 1$ and $4.95n$ in the repository [7]. We read only the README of [7].
- $f(n) = \Theta(n^{3/2} (\log n)^{1/2})$. The lower bound is in [1]. The upper bound has a Lean proof
  by Liesegang [8] and a separate manuscript by Q. Gu [9], both of 2026 and unrefereed.

**What remains open.** The constant in $F(n) = \Theta(n)$. Brandt expects $2n < F(n) < 6n$ for large
$n$. A public project [10] works towards $2n < F(n)$, which would imply our bound; when we looked
(December 2026), each of its routes still had an unproved step.

Our searches were not exhaustive, and we make no claim of priority. We did not obtain the original
file of [5] during the final search. If you know of earlier work, please open an issue.

## Lean formalization

Lean v4.37.0 and mathlib v4.37.0. The main theorems, in [`Erdos1182.lean`](Erdos1182.lean), are

```lean
theorem Erdos1182.main :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      G.Connected → (G.edgeSet.ncard : ℝ) ≤ (6 / 5 + c) * n → IsGood G

theorem Erdos1182.floor_le_F :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ⌊(6 / 5 + c) * (n : ℝ)⌋₊ ≤ F n
```

- **Hypotheses:** none. Turán's theorem and Hall's theorem come from mathlib. The concentration bound
  for a random injection is proved in `Erdos1182/Placement.lean`.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` in the project.
- **Definitions:** in Lean, `F n` is the largest such `q` with `q ≤ n.choose 2`. The cap is the largest
  possible number of edges and only matters when every connected graph on `n` vertices is good.

Build:

```bash
lake exe cache get
lake build
```

Check the claim. [`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean) imports
mathlib only and contains every definition and both statements, so it is the one Lean file to read.

```bash
comparator/check-conformance.sh
```

builds the group and audits the axioms. The full
[leanprover/comparator](https://github.com/leanprover/comparator) run also checks that the proved
statements are the ones in `Challenge.lean`, and rechecks the proofs with two kernels (nanoda and
Lean). The commands are in [`comparator/README.md`](comparator/README.md).

| File | Content (sections of `proof.md`) |
|---|---|
| `Erdos1182.lean` | definitions, $R(K_3, G) \ge 2n - 1$, statements of the lemmas, main theorems |
| `Erdos1182/Basic.lean` | partial embeddings, Lemma 1 |
| `Erdos1182/Counts.lean` | Lemmas 2 and 3, display (6), edge counts of a core |
| `Erdos1182/Reduction.lean` | reduction of a connected graph to a core (Section 1) |
| `Erdos1182/Placement.lean` | Lemma 4 (random placement) |
| `Erdos1182/Failure.lean` | failure sets (Section 2) |
| `Erdos1182/Contradiction.lean` | Lemma 7 and Section 3 |
| `Erdos1182/Core.lean` | failure sets from Lemma 4 and display (6); end of the proof |

## Other files

The proof does not depend on any of the programs.

- [`param_scan.py`](param_scan.py): a heuristic scan of the limiting inequalities. It suggests that
  this argument stops near slope $1.208$.
- [`certify.c`](certify.c): a floating-point check of the numerical input to Kataria's upper bounds.
  The constants there are his.
- [`ref1_checks.py`](ref1_checks.py), [`ref1_lemma1.py`](ref1_lemma1.py),
  [`ref1_more.py`](ref1_more.py): checks run by the AI referee.
- [`referee/1182-proof1.json`](referee/1182-proof1.json): the referee report, unedited.

## How this was produced and checked

- AI agents (Anthropic Claude models) wrote the proof, during a sweep of the Erdős problems in
  December 2026. The proof is by claude-opus-5-6, dated 2026-12-24.
- One AI referee, from the same model family, checked the proof line by line and confirmed it. Its
  web search was not available, so it left the question of novelty open. A separate AI search on
  2026-12-26 compared the sources listed here.
- AI agents wrote the Lean formalization on 2026-12-26. Lean checks the proofs; whether the
  definitions say what they should is for the reader to judge from `Challenge.lean`.
- No human has peer reviewed the proof or the formalization.

## References

1. S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, R. H. Schelp, An extremal problem in
   generalized Ramsey theory, Ars Combin. 10 (1980), 193–203.
   https://www.renyi.hu/~p_erdos/1980-04.pdf
2. C. Fan, Q. Lin, Asymptotically optimal Ramsey goodness of sparse graphs versus odd cycles and
   paths, arXiv:2507.11835 (version 1, 2025-07-16; version 5, 2025-12-29).
3. P. Kataria, Two remarks on a Ramsey goodness problem of Burr, Erdős, Faudree, Rousseau and Schelp,
   version 2, 2026-12-04. https://github.com/Sovi11/erdos-1182
4. sntntHb, https://github.com/sntntHb/erdos-1182-lower-bound (read at the commit of 2026-12-08).
5. S. Brandt, Expanding graphs and Ramsey numbers, Freie Universität Berlin, preprint A 96-24, 1996.
6. V. Nikiforov, C. C. Rousseau, Ramsey goodness and beyond, Combinatorica 29 (2009), 227–262.
   arXiv:math/0703653
7. rpinho, https://github.com/rpinho/math-certificates (directories `erdos/1182` and
   `erdos/1182-495`). The bound $5n - 1$ is also claimed at
   https://github.com/omar7550/math-open-problems.
8. Liesegang, https://github.com/Liesegang/erdos-1182-lean, 2026-11-28.
9. Q. Gu, manuscript, 2026-09-10. https://doi.org/10.5281/zenodo.22697302
10. https://github.com/lefttosolve2/open-math-agents

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data; MIT for code, including all Lean code.
