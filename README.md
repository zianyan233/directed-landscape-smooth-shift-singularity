# A smooth potential is detectable in the directed landscape

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554462.svg)](https://doi.org/10.5281/zenodo.25554462)

**Lane 40 · Acta Mathematica, Question 14.6.** The directed landscape and
its shift by any nonzero smooth compactly supported spacetime potential are
mutually singular. For the zero potential the density is 1. More strongly, a
statistic of the full field recovers the time integral of the added potential
at every rational spatial position and on every rational time interval.

## Artifacts

- [Exact target and venue audit](TARGET.md)
- [Complete proof (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)
- [Adversarial proof review](REVIEW.md)
- [Lean 4 + Mathlib](lean/LandscapeShift.lean) · [build and axiom audit](lean/build.log)
- [Exact rational replay](verification/exact_checks.py) · [verification log](verify.log)

The estimator uses one source per short time slab, parabolically corrected
Airy₂ samples at the destinations, and independent time slabs. The
deterministic part uses the cost of a detour from the straight chord to bound
the influence of the potential on *every* competitive path.

## Reproduce locally

From the repository root with Elan and Python 3:

```sh
(cd lean && lake exe cache get)
python3 verification/check_lean.py
python3 verification/exact_checks.py
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

The Lean build uses the shared advisory lock and records all explicit axiom
checks. The Lean declaration group treats the cited landscape/Airy₂ inputs
as hypotheses of generic sampling and variational theorems. It does not
formalize the Airy process construction, nor the compact-open law of the
concrete shifted field. Those steps are in the mathematical proof and its
citations. The rational replay tests exact identities and rates, not samples
from the continuous landscape.

Independent research note, not journal-reviewed. No remote publication or
email was performed.
