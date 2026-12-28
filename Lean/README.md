# Critical Casimir forces in three-dimensional Ising films

K. Hübner · Lean 4 proof companion · version 0.3.0 · 28 December 2026

Theorem 1 separates the inverse-cube bounds, convergence of amplitudes and the strict ratio. The corresponding entry points are [film_orders](Casimir/CubicOrder.lean), [film_amplitudes](Casimir/Limit.lean) and [limiting_ratio](Casimir/StrictFilm.lean). These results take bounds and inequalities for real sequences as hypotheses. The paper verifies them for the physical film.

## Reproduction

Run from the directory containing this file with Git and elan installed. Allow downloads for the pinned toolchain and dependencies. Keep the supplied manifest. The cache step speeds up a new machine.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run Replay.lean
```

The toolchain is Lean 4.29.0. The manifest fixes mathlib at 8a178386ffc0f5fef0b77738bb5449d50efeea95 and also fixes its dependencies. The local verification used cached dependencies with all nine checkouts matching their pinned revisions. No global LEAN_PATH was needed. [Build](../Checks/Build.log) records a fresh build of the project modules against those dependencies. The [axiom audit](../Checks/Audit.log) visits the transitive dependency trees of every project declaration, including private and generated ones. The [replay](../Checks/Replay.log) imports the external dependencies alone and rechecks safe project declarations with Lean's kernel. The root import file contributes no theorems, so the module counts differ by one. Across 30 proof modules the audit counts 493 declarations, including generated auxiliaries. The root module imports the other 30.

## How to read the verification

For a residual v, the scaled sequence is n²v(n) and its scaled forward drop is n³(v(n) − v(n+1)). The signed residual for opposite walls uses the negative log ratio. In the formal theorem the three drops are **magnitudes**. Use signs −, +, − to recover the physical forces.

`Limit.Input` requires an eventual positive lower bound, an eventual upper bound and the comparison of equation (7) for every sufficiently fine pair of meshes at each fixed aspect ratio. It makes no assumption that the scaled sequence has a limit. The assembly also requires convexity of the residuals and the difference, a positive scaled lower bound for that difference and monotonicity of the periodic residual. The even-period statistic uses 2n as the period, accounting for the factor four in the residual and the factor two from taking a forward drop.

| Module | Checked part of the argument |
|---|---|
| [Area](Casimir/Area.lean) | Common-multiple proof of the area limit and its perimeter error from the cut estimate |
| [DataTrace](Casimir/DataTrace.lean) | Transfer normalization, detailed balance, stationary kernel and doubled trace identity from matrix hypotheses |
| [DataPack](Casimir/DataPack.lean) | Cost of a correlated pair, a conditional reveal with relative probability bounds and the product estimate |
| [Data](Casimir/Data.lean) | Second moments under stochastic maps, patch cost and comparison with the actual posterior marginals |
| [DataPins](Casimir/DataPins.lean) | Extreme assignment bounds on weighted pin ratios given the appropriate conditional orders |
| [Strict](Casimir/Strict.lean) | Curvature from the product inequality. Also includes the conditional variance and Taylor estimates of an alternative proof of the strict gap, superseded in the paper by Section 3.2 |
| [Order](Casimir/Order.lean) | Sign ordering from finite-width curvature, the four-layer product inequality and mixing, then passage to width limits |
| [Mesh](Casimir/Mesh.lean) | Integer collar construction, uniform tail estimate, Cauchy limit and equality for two sequences admitting comparisons in both directions |
| [Screen](Casimir/Screen.lean) | Average over earlier pins, control of conditional ranges, reveal sum, first crossing, finite projection estimates, Gaussian shifts and mixtures from the moment generating identity |
| [Overlap](Casimir/Overlap.lean) | Integrated squared difference and total variation Cauchy criterion from a common two-index density overlap limit with integrable products |
| [Wall](Casimir/Wall.lean) | Sufficient threshold for a local flip, transfer expectations and curvature from association of the tilted path |
| [WallCompare](Casimir/WallCompare.lean) | Monotone reweighting, comparison of both ends and the four-step shift |
| [Secants](Casimir/Secants.lean) | Discrete force orders and limits, including variable rows and fixed shifts |
| [SecantsFilm](Casimir/SecantsFilm.lean) | Even to arbitrary periods, coefficient conversion and strict ordering |
| [SecantsWidth](Casimir/SecantsWidth.lean) | Wide films and the criterion for changing the subtracted pressure from explicit seam estimates |
| [UniformGap](Casimir/UniformGap.lean) | From order bounds and convexity for the attractive residual and the gap, strict separation by a single factor at every thickness, without a mesh comparison |
| [Clip](Casimir/Clip.lean) | From exponential moments, mean-square projection control, convergence of bounded probes of projected overlaps and the Gaussian identity, the total variation Cauchy criterion |
| [Spin](Casimir/Spin.lean) | Finite ferromagnetic Ising lattice condition for real fields, the Gaussian likelihood update, grouping and passage to positive limits |
| [PinOdds](Casimir/PinOdds.lean) | Marginalization and association from a lattice weight, conditional odds for arbitrary pins, averaged increments and the pointwise covariance estimate |
| [Power](Casimir/Power.lean) | The mean and second moment estimate at every inverse power of the precision from the envelope, source bounds and scale inequalities |
| [Midpoint](Casimir/Midpoint.lean) | The folded FKG estimate given the lattice and order hypotheses, the force difference calculation and the limiting ratio bound of 4/3 |
| [Limit](Casimir/Limit.lean) | Three amplitude limits and the strictly positive limiting difference from the stated inputs |
| [CubicOrder](Casimir/CubicOrder.lean) | All four cubic order estimates and a uniform strict factor for every thickness without cross-scale convergence |
| [Tetra](Casimir/Tetra.lean) | Distances, directions and strictness from a differentiable homogeneous function with the six one-edge comparisons |
| [FoldCross](Casimir/FoldCross.lean) | Cancellation of the two cross pairings from a law-preserving involution and the expansion into mixed terms |
| [ExpGap](Casimir/ExpGap.lean) | Passage from all mixed-power signs to an exponential covariance bound |
| [SoftCost](Casimir/SoftCost.lean) | A lower bound on the negative log moment ratio from the reflected cumulant gap and sign hypotheses |
| [Packed](Casimir/Packed.lean) | Three conditional log errors, summation over disjoint groups and passage to the density limit |
| [Slab](Casimir/Slab.lean) | The error 8C/q, uniform choice of q and the strict comparison of limiting amplitudes |
| [StrictFilm](Casimir/StrictFilm.lean) | Scaled and unscaled force ratios tend to the same value strictly above 4/3 from the slab bound, mesh comparisons, residual bounds and convexity |

## Hypotheses of the formal results

For Appendix A, `Tetra.strict_fold` takes the smooth local length description at the regular shape, its positive value, radial law of negative degree and the folded inequality along each coordinate as hypotheses. It proves a strict inequality at that shape. `SoftCost.soft_cost` is a separate finite-law result. It takes the positive cumulant difference, reflection invariance, the mixed signs, positivity of the joint exponential moment and a bound on the product of means. `Packed.density` assumes the count, conditional cost bounds and the comparison with the enlarged cost. `StrictFilm.limiting_ratio` assumes, for a single c > 0, all large integers q and then all n large enough depending on q, that

    c ≤ n² [h₋(n−⌊n/q⌋) − h₊(n−⌊n/q⌋) − h₋(2n)].

It obtains the amplitude limits and 3a₋/4 − a₊ ≥ c/2. None of those limits or the strict ratio are input hypotheses. These lemmas are separate. The cumulant estimate for the actual test functions, the geometry of the packing, field monotonicity and Markov factorization of the slab are supplied in the paper.


For Section 3.2, `Casimir.Midpoint.agreement_reweight` checks the opposite covariance sign under the lattice condition for positive weights and the stated monotonicities. In the film these tests are the conditional probabilities of the middle event and the extra pins. The physical identification of the agreement weights and the order properties of these tests remain in the paper. `force_comparison` takes the decreasing midpoint residual as input for positive distances. `amplitude_ratio` takes the eventual inequality h₋(2d) ≤ h₋(d) − h₊(d), two scaled residual limits and positivity of a₊. It proves 4/3 ≤ a₋/a₊. The result is a bound on the limit, separate from the uniform strict inequality in `UniformGap.lean`.

The theorem `Casimir.Secants.uniform_ratio` takes two order bounds on signed residuals and two convexity statements. It gives a positive uniform margin for every separation starting at one. `Casimir.Limit.film_amplitudes` is a separate theorem with stronger hypotheses for the large-distance limits.

For Figure 1 and Section 4.3, `Casimir.Mesh.room` checks the integer choice of mesh with the prescribed number of bonds between the two facing layers. The geometric comparison of the actual lattice statistics is a separate step.

For Section 5.2, `Casimir.Clip.observation_cauchy` takes `Approximation.tail`, `project` and `weak` for finite replica laws. These correspond to (9), the projection estimate and bounded probes of the projected signals. The common limit of untruncated exponential overlaps is no longer needed as an assumption for this route. The Gaussian overlap formula is an explicit input. Section 5.3's local screening theorem is also external.

For Section 5.4, `Casimir.Spin.gibbs` proves the lattice condition for a finite collection of bonds with nonnegative couplings and real fields. `Casimir.Screen.rare_increment` then works with a normalized finite posterior satisfying that condition and the explicit bounds for separation and the two extreme patch assignments, applied to each extreme end. `rare_collar` uses the endpoint and martingale identities and the increment bounds to prove the coefficient 8 in the covariance estimate. `screening_power` handles the second moment and the dependence on precision from that envelope. The bound is uniform over labels for a fixed geometry. It gives no rate in film thickness.

## Limits of this check

The modules include separate lemmas with explicit hypotheses. They do not form a complete formal derivation starting from a cubic graph. Among the written steps are the construction of the infinite Gibbs and cylinder laws, verification of convergence for the actual marginals, the signed-field covariance comparison, identification of each finite patch law with the corresponding conditional martingale step, the geometric partition and shell construction, and the proof that the actual film satisfies the comparison in (7). The continuum steps include weak convergence, the infinite-dimensional projection estimates, exponential integrability and the use of the exterior screening theorem. The Lean project of Chang, Liu, Ma and Xu is cited in the paper. It is not imported, rebuilt or audited by this companion. The finite Python calculations are diagnostics and no Lean theorem depends on them.
