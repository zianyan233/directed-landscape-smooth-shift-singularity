# Adversarial review of the proof

This is an internal proof audit, not journal peer review or evidence of
publication. The result is a negative answer to the version-of-record
Question 14.6, with a recovery statement stronger than a counterexample.

| Objection tested | Resolution |
|---|---|
| The Airy sheet along the spatial diagonal is not an Airy₂ slice. | Each slab uses one fixed source and multiple destinations. After adding the parabola, this is exactly the stationary Airy₂ marginal by DOV Definitions 8.1 and 10.1 and Lemma 10.2. No diagonal-covariance claim is used. |
| The Airy₂ values in a row are dependent. | Use the absolute covariance sum and (O(j^{-2})) from Shinault–Tracy, Eq. (2); sign of the covariance is immaterial. Independent increments are used only for *open* time slabs, which are disjoint even when consecutive. |
| More samples could wash out a local shift or send destinations outside the region. | For (q=2^k), (n=q^6), (m=q^3), both (n d^{2/3}/m) and (m d^{2/3}) are (w^{2/3}/q). The contribution of a constant potential in a time window is exactly (w h), not (dh), because the statistic divides by (m) only. |
| The two laws are observed through one realization each, not repeated landscape draws. | Independence is within the rows in a single mesh. The probability of a large residual is summable over meshes. The first Borel–Cantelli lemma requires no independence between meshes. |
| A perturbed optimizer might leave the analyzed spatial box, particularly under a negative shift. | Analyze the first hit of a fixed tube, not the unbounded portion of the path. The parabolic deficit is at least (4r^2/d), with locally bounded errors even as one subduration goes to zero. Any exit loses more than the maximum possible (2Bd) gain relative to a perturbed evaluation of an original optimizer. The supremum need not be attained. |
| Evaluating only the original geodesic is a one-sided comparison. | The original geodesic supplies the lower bound; excluding all expensive exits and bounding the weight of every remaining path supplies the upper bound. This handles both potential signs. |
| The shifted law is not automatically the law of a measurable continuous field. | The proof includes localized mesh approximations, geodesic concatenation, a uniform path modulus for competitive paths, and a countable supremum for each evaluation. It also proves the prescribed path-length identity, rather than silently substituting a perturbation of endpoint values. |
| Singularity of coordinate marginals is not implied, and convergence is on the underlying probability space. | The event is the limit of a common sequence of finite evaluation statistics on the field space itself. A countable intersection of convergence statements is used for rational triples; no common null set is asserted over uncountably many potentials. |
| A random coupling of two different potentials could translate the laws without making them singular. | For deterministic distinct potentials the same measurable function has different deterministic limits. The argument neither assumes independence of the shifted fields nor requires choosing a coupling in the separating event. |
| Could the question refer to local absolute continuity? | The event uses only coordinates from an arbitrarily small fixed time window and a fixed compact spatial region where the potentials differ. It already separates the two full-field laws in the statement. It makes no claim on a single finite list of coordinates. |

## Other approaches considered

- **Time-only sampling at a fixed source/destination:** the statistical
  noise has variance proportional to (n d^{2/3}), which diverges at fixed
  total time. This does not prove impossibility of time-only methods; it
  explains why a simple time-only sum fails.
- **Spatial-only average:** a spatial row can reduce variance, but after
  dividing by the duration to read the drift, the signal-to-noise estimate
  is insufficient on a fixed bounded sampling window. Combining temporal
  independence with a spatial covariance sum gives simultaneous drift
  recovery and summability.
- **Diagonal samples and direct change of measure:** would require a
  joint sheet result or a law for an underlying noise under the proposed
  shift. The single-source method avoids both assumptions.

The hand proof cites published landscape and Airy₂ inputs. The Lean model
checks the finite variance calculation, almost-sure noise bound, measurable
law separation, and deterministic geometric/variational estimates with
explicit input hypotheses. It does not prove the cited construction or the
global mesh-to-continuous-field argument in Mathlib.
