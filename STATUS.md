STATUS: SOLVED

**Lane 40 — negative answer to Acta Mathematica Question 14.6.**
For every nonzero smooth compactly supported potential, the shifted directed
landscape law is mutually singular with the original law. For zero potential
the laws coincide and the density is 1. The argument also separates the laws
of any two distinct such potentials via time integrals recovered from the field.

- [Exact target and collision audit](TARGET.md)
- [Complete proof](paper/main.pdf) and [source](paper/main.tex)
- [Adversarial review](REVIEW.md)
- [Locked Lean/Mathlib build and axiom audit](lean/build.log)
- [Exact verification log](verify.log)

Lean checks the geometric and probabilistic proof components in an explicit
input model, not the construction of the directed landscape or the Airy₂
process. The paper gives the analytic identification and the proof in full,
using the cited background results. Internal verification only; not a claim
of journal acceptance. No push or email.
