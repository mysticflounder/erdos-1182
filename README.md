# Connected graphs with at most (6/5 + c)n edges are K₃-good (Erdős Problem #1182)

Problem page: https://www.erdosproblems.com/1182

For a graph $G$, let $R(K_3, G)$ be the least $N$ such that every red/blue colouring of the edges of
the complete graph on $N$ vertices contains a red triangle or a blue copy of $G$. Every connected
graph $G$ on $n$ vertices has $R(K_3, G) \ge 2n - 1$, and $G$ is called *good* if equality holds.
$f(n)$ is the largest number of edges of a good connected graph on $n$ vertices, and $F(n)$ is the
largest integer such that every connected graph with $n$ vertices and at most $F(n)$ edges is good.
Burr, Erdős, Faudree, Rousseau and Schelp asked for estimates of $f(n)$ and $F(n)$, and in particular
whether $F(n)/n \to \infty$.

This repository proves $F(n) \ge \lfloor (6/5 + c)\,n \rfloor$ for an absolute constant $c > 0$ and
all large $n$. **This is not the best bound that has been announced:** a later public manuscript
states $\lfloor 5n/4 \rfloor$ (see below).

**Paper:** [`paper/erdos-1182.pdf`](paper/erdos-1182.pdf), version 1.0.0, 30 December 2026.

## Prior and concurrent work

### Lower bounds for F(n)

The table omits some smaller slopes that follow from goodness theorems about larger families of
graphs.

| Date | Bound | Source | Status |
|---|---|---|---|
| 1980 | $(17n+1)/15$ for $n \ge 4$ | Burr, Erdős, Faudree, Rousseau, Schelp [1] | published |
| 2025 | $\lfloor (1 + 1/324)\,n \rfloor$ for $n \ge 17$ | Fan and Lin [2], Theorem 1.5 at $k = 3$ (our specialization) | preprint |
| 2026-09-28 | $n + \lfloor (n-1)/6 \rfloor$ for $n \ge 4$ | Kataria [3]; proof repaired 2026-12-04 | unrefereed |
| 2026-12-02 to 12-04 | $43\,F(n) \ge 51n - 46$ for $n \ge 4$ (after $139/119$ and $13/11$) | K. Takeyama [4] | Lean, unrefereed |
| 2026-12-24 (date of writing; not public then) | $\lfloor (6/5 + c)\,n \rfloor$ for large $n$ | this repository | Lean; no human review |
| 2026-12-27 | $\lfloor 5n/4 \rfloor$ for large $n$ | D. Seijo, with Claude [5] | hand proof; no human review; not formalized |

We know of no source dated before 24 December 2026 that states a lower bound with slope $6/5$ or
more. For moderate $n$ the bound of [4] is the one to use: it holds for every $n \ge 4$, and it covers
every graph covered by the rows of 1980, 2025 and 2026-09-28.

### The claim F(n) ≥ ⌊5n/4⌋

[palmentropyc/erdos-1182](https://github.com/palmentropyc/erdos-1182), published 2026-12-27, states:

> There is a number $n_0$ such that for every $n \ge n_0$ every connected graph $G$ with $n$ vertices
> and at most $5n/4$ edges satisfies $R(K_3, G) = 2n - 1$. Hence $F(n) \ge \lfloor 5n/4 \rfloor$ for
> every $n \ge n_0$.

If correct, it implies our theorem with $c = 1/20$.

- **Method.** A hand proof. It uses Sidorenko's theorem $R(K_3, J) \le 2e(J) + 1$ as a black box [6].
  No $n_0$ is given; the proof needs $n > 2^{2016}$.
- **Review status.** Written by Claude Opus 5.6 at the request of Daniel Seijo. The authors state
  that no human mathematician has checked it. It is not formalized. AI agents re-read it, including
  two readings on [Erdős Problem a Day](https://erdosproblemaday.com/submission/fc10s4) with the
  verdict "verified". None of this is peer review.
- **What we checked.** One AI reading on 2026-12-29, at commit `3df7bde`, of Lemmas 1–8 and both
  final cases, including the numerical constants. We found no gap affecting the statement. We did not
  run their programs, did not check the proof of the black-box theorem, and formalized nothing. This
  was not an adversarial audit, and we do not present their statement as established.

### Other results on the problem

- $F(n) = \Theta(n)$, so $F(n)/n$ does not tend to infinity. Brandt [7] has $F(n) \le 84n$ for large
  $n$ (preprint, 1996; recorded on the problem page), and Theorem 5.1 of Nikiforov and Rousseau [8]
  gives $F(n) < 50n$ for large $n$.
- Smaller upper bounds for large $n$ are claimed in unrefereed work of 2026: $11n/2$ [3, 9],
  $5.03n$ [3], $(6-\delta)n$ [10], and $5n - 1$ and $\lfloor 99n/20 \rfloor - 1$ [11]. We did not
  check these.
- $f(n) = \Theta(n^{3/2} (\log n)^{1/2})$. The lower bound is in [1]. Matching upper bounds are claimed
  by Liesegang [12] (Lean) and Q. Gu [13] (manuscript).
- Brandt expects $2n < F(n) < 6n$. A public project [14] works towards $2n < F(n)$ for large $n$,
  which would imply, for large $n$, every lower bound above; on 2026-12-29 each of its routes still
  had a step without a proof, as far as we could tell from its files.

The searches behind this section (26 and 29 December 2026) were not exhaustive. We did not have
access to MathSciNet and did not obtain the original text of [7]. We make no claim of priority. If
you know of earlier work, please open an issue.

## What this repository contains

| Claim | Label |
|---|---|
| There are $c > 0$ and $n_0$ such that every connected graph with $n \ge n_0$ vertices and at most $(6/5 + c)\,n$ edges is good | **PROVEN**: formalized in Lean without hypotheses; the written proof was also read by one AI referee. No human review. |
| $F(n) \ge \lfloor (6/5 + c)\,n \rfloor$ for large $n$ | **PROVEN**, same checks. |
| The two-step argument used here stops near slope $1.208$ | **HEURISTIC**: a grid scan of its limiting inequalities ([`scripts/param_scan.py`](scripts/param_scan.py)). It says nothing about other arguments. |

The constant $n_0$ is not computed. The constant in $F(n) = \Theta(n)$ remains open.

**What is new here, as far as we found.** When the embedding cannot be completed, the failure is
recorded in a small "failure set" and in a graph on the positions; a dichotomy for the clique number
of that graph, and a second placement into a neighbourhood in it, give the contradiction.

**What is taken from others.**

- The reductions to a core and the greedy embedding lemma are Lemmas 1.3 and 1.2 of [1]; the removal
  of pendant triangles is Lemma 4 of [3].
- The first step of the embedding is in Takeyama's earlier proof [4] (version 1.0.0, 2026-12-02):
  place the core vertices of degree at least three into a largest independent set of the red graph,
  average over the placements, and match the vertices of degree two by König's or Hall's theorem.
  [5] credits it in the same way.
- Lemma 1.4 of [1] fails for two triangles joined by an edge. Kataria found this and showed how to
  repair its use [3]. Our proof does not use that lemma.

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
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. The project has no `sorry` and no
  `native_decide`.
- **Definitions:** in Lean, `F n` is the largest such `q` with `q ≤ n.choose 2`. The cap is the largest
  possible number of edges and only matters when every connected graph on `n` vertices is good.
- **Not formalized:** any upper bound, anything about $f$, any result of the works listed above
  (including the $5n/4$ claim), and the heuristic scan.

Build (needs [elan](https://github.com/leanprover/elan); the last step also needs `jq`):

```bash
lake exe cache get                  # mathlib build cache
lake build                          # the library Erdos1182
lake build Headline                 # comparator/Headline: Challenge and Solution
comparator/check-conformance.sh     # builds Headline and audits the axioms
```

[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean) imports mathlib only and
contains every definition and both statements, so it is the one Lean file to read. The full
[leanprover/comparator](https://github.com/leanprover/comparator) run also checks that the proved
statements are the ones in `Challenge.lean`, and rechecks the proofs with two kernels (nanoda and
Lean). The commands are in [`comparator/README.md`](comparator/README.md), and
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) runs both checks.

| File | Content (lemma numbers of the paper) |
|---|---|
| `Erdos1182.lean` | definitions, $R(K_3, G) \ge 2n - 1$, statements of the lemmas, main theorems |
| `Erdos1182/Basic.lean` | partial embeddings, Lemma 1 |
| `Erdos1182/Counts.lean` | Lemmas 2 and 3, display (6), edge counts of a core |
| `Erdos1182/Reduction.lean` | reduction of a connected graph to a core |
| `Erdos1182/Placement.lean` | Lemma 4 (random placement) |
| `Erdos1182/Failure.lean` | failure sets, Lemmas 5 and 6 |
| `Erdos1182/Contradiction.lean` | Lemma 7 and the contradiction |
| `Erdos1182/Core.lean` | failure sets from Lemma 4 and display (6); end of the proof |

## Other files

The proof does not depend on any of the programs.

- [`paper/`](paper/): the paper and its LaTeX source. Rebuild with
  `cd paper && latexmk -pdf erdos-1182.tex`.
- [`proof.md`](proof.md): the working text from which the formalization was made. It uses the same
  lemma and display numbers as the paper; the Lean sources refer to it.
- [`referee/`](referee/): the AI referee's report and programs.
- [`scripts/param_scan.py`](scripts/param_scan.py): the heuristic scan.
  `uv run scripts/param_scan.py 0.2 0.2075 0.2085` reports no surviving grid point for the first two
  values and one for the third.

## How this was produced and checked

- AI agents (Anthropic Claude models) wrote the proof. It is dated 2026-12-24.
- One AI referee, from the same model family, checked the proof line by line and confirmed it. It
  could not search the web, so it left novelty open.
- AI agents wrote the Lean formalization (2026-12-26) and the paper (2026-12-29). Lean checks the
  proofs; whether the definitions say what they should is for the reader to judge from
  `Challenge.lean`.
- No human has peer reviewed the proof, the formalization or the paper.

## How to cite

DOI (all versions): [10.5281/zenodo.25784519](https://doi.org/10.5281/zenodo.25784519).

See [`CITATION.cff`](CITATION.cff). In BibTeX:

```bibtex
@misc{McKenna2026Erdos1182,
  author       = {McKenna, Adam},
  title        = {Connected graphs with at most $(6/5+c)n$ edges are $K_3$-good},
  year         = {2026},
  doi          = {10.5281/zenodo.25784519},
  howpublished = {\url{https://github.com/mysticflounder/erdos-1182}},
  note         = {Version 1.0.0. Manuscript and Lean formalization}
}
```

## References

1. S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, R. H. Schelp, An extremal problem in
   generalized Ramsey theory, Ars Combin. 10 (1980), 193–203.
2. C. Fan, Q. Lin, Asymptotically optimal Ramsey goodness of sparse graphs versus odd cycles and
   paths, https://arxiv.org/abs/2507.11835
3. P. Kataria, Two remarks on a Ramsey goodness problem of Burr, Erdős, Faudree, Rousseau and Schelp,
   version 2, 2026-12-04. https://github.com/Sovi11/erdos-1182
4. K. Takeyama, https://github.com/sntntHb/erdos-1182-lower-bound (read at commit `dca1270`);
   version 3.0.0, https://doi.org/10.5281/zenodo.24808740; version 1.0.0,
   https://doi.org/10.5281/zenodo.24733974
5. D. Seijo (repository `palmentropyc/erdos-1182`), https://github.com/palmentropyc/erdos-1182,
   commit `3df7bde`, 2026-12-27.
6. A. F. Sidorenko, The Ramsey number of an N-edge graph versus triangle is at most 2N+1, J. Combin.
   Theory Ser. B 58 (1993), 185–196.
7. S. Brandt, Expanding graphs and Ramsey numbers, Freie Universität Berlin, preprint A 96-24, 1996.
8. V. Nikiforov, C. C. Rousseau, Ramsey goodness and beyond, Combinatorica 29 (2009), 227–262.
   https://arxiv.org/abs/math/0703653
9. K. Takeyama, upper bound, https://doi.org/10.5281/zenodo.24689762
10. Y. Yu, https://doi.org/10.5281/zenodo.24703486
11. rpinho, https://github.com/rpinho/math (directories `erdos/1182` and `erdos/1182-495`).
12. Liesegang, https://github.com/Liesegang/erdos-1182-lean
13. Q. Gu, manuscript, https://doi.org/10.5281/zenodo.22697302; also
    https://hexagonmath.org/abs/2612.00610v1
14. https://github.com/lefttosolve2/open-math-agents

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text, including the paper, and data; MIT for code, including
all Lean code.
