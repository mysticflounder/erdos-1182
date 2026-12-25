# Erdős Problem #1182: a result from the December 2026 sweep

Problem page: https://www.erdosproblems.com/1182

## The problem (as stated on the problem page)

Let $f(n)$ be maximal such that there is a connected graph $G$ with $n$ vertices and $f(n)$ edges such that 

$$ R(K_3,G)= 2n-1. $$

 Let $F(n)$ be maximal such that every connected graph $G$ with $n$ vertices and $\leq F(n)$ edges has 

$$ R(K_3,G)= 2n-1. $$

 Estimate $f(n)$ and $F(n)$ . In particular, is it true that $F(n)/n\to \infty$ ?

## Result

PROVEN: there are absolute constants c > 0 and n_0 such that every connected graph G with n >= n_0 vertices and at most (6/5 + c)n edges satisfies R(K_3, G) = 2n - 1; hence F(n) >= floor((6/5 + c)n) for n >= n_0.

Outcome type: `partial_result`. Problem status after this sweep: `SOLVED`.
Tractability grade of what remains: `resolved`.

The full proof is in [`proof.md`](proof.md). Supporting programs and certificates, if any, are in this repository.

## How this was produced and checked

- The proof was written by an AI agent (claude-opus-5-6, Anthropic) during an automated sweep of the Erdős problems on 2026-12-24.
- It was then checked line by line by independent AI referee agents (same model family), whose reports are included:
- `referee/1182-proof1.json`: verdict **confirmed**, scope `special_case_or_variant`
- No human has refereed this proof. "PROVEN" above means that every AI referee confirmed it; it is not peer review.
- The referees searched for earlier work (local library, arXiv, the web, the problem page where reachable); their reports name no earlier source for this result. Those searches were not exhaustive. If you know of earlier work, please open an issue.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
