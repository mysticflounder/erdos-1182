# AI referee report

[`1182-proof1.json`](1182-proof1.json) is the report of an AI referee (an Anthropic Claude model, the
same family as the model that wrote the proof) on [`../proof.md`](../proof.md), made before the Lean
formalization. It is not peer review. The only change made to it here is the directory name of the
referee's programs. It also mentions `certify.c`, a check of another author's upper bound that the
proof does not use and that is not included.

The programs are the referee's own checks. None of them is part of the proof.

| Program | Run from the repository root | Needs |
|---|---|---|
| `ref1_checks.py` | `uv run referee/ref1_checks.py` | [uv](https://github.com/astral-sh/uv) |
| `ref1_lemma1.py` | `uv run referee/ref1_lemma1.py 6` | `uv`, `geng` from nauty |
| `ref1_more.py` | `uv run referee/ref1_more.py` | `uv`, `geng` from nauty |

The report describes what these tests cover and where they are thin.
