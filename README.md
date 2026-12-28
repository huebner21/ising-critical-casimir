# Critical Casimir forces in three-dimensional Ising films

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527) · 28 December 2026 · Preprint

[Read the paper](Paper/Casimir.pdf) · [LaTeX source](Paper/main.tex) · [Lean guide](Lean/README.md) · [Exact finite checks](Checks/check.py)

## What is new

We derive matching **d⁻³ upper and lower bounds** for the force per unit area in the critical simple cubic Ising film **without assuming finite-size scaling, hyperscaling or any critical exponent**. The inverse-cube law is a longstanding prediction. The lattice argument gives the order for like fixed walls, opposite fixed walls and periodic boundaries. It also shows that the excess of repulsion over attraction has the same order, so the two signed forces do not cancel at leading order.

The thickness difference of the wall-reversal cost gives the sum of the two force magnitudes. Here we control the individual magnitudes and their difference. We use additional bulk results for the existence of positive limiting amplitudes and the strict limiting ratio.

## Comparing the forces

Section 3.2 applies [van Beijeren’s spin comparison](https://webspace.science.uu.nl/~beije101/pub/InterfaceSharpness.pdf#page=5) to a whole middle layer. Writing R for repulsion and A for attraction in magnitude, taking a thickness difference gives, at every finite ferromagnetic coupling,

$$ R_d-A_d\ \ge\ R_{2d}+R_{2d+1}. $$

At criticality repulsion exceeds attraction at every separation. The factor **4/3 concerns the limiting ratio**. Multiplying the comparison by $d^3$ and taking the limit gives $2(a_--a_+)\ge a_-/2$, so $a_-/a_+\ge 4/3$. The summed comparison also follows from [Ding, Song and Sun](https://arxiv.org/abs/2107.09243).

Appendix A excludes equality by comparing a regular tetrahedron with a reflected configuration. The extra cost per unit area of fixing the middle layer between opposite walls is at least $c_* d^{-2}$ for all sufficiently large $d$. Thus $3a_-/4-a_+\ge c_*>0$, giving $a_-/a_+>4/3$. This step uses the [four-point comparison](https://hexagonmath.org/pdf/2612.02172v1#page=10) and the [bulk scaling theorem](https://hexagonmath.org/pdf/2612.03251v1#page=5) of Chang, Liu, Ma and Xu. By convergence, the ratio also exceeds 4/3 for all sufficiently large separations. The proof gives neither a threshold nor an explicit margin above 4/3. Section 7.1 explains how the simulation estimates compare with this result.

Section 1.3 separates earlier inequalities from the film limit argument. [Huang, Theorem 16.5](https://hexagonmath.org/pdf/2612.02399v2#page=98) uses two noisy neighbourhoods to compare kernels across a gap. Here we transport the probabilities of individual wall assignments between meshes and account for the change in separation. The mathematical inputs are detailed in Sections 2, 4 and 5.

The signed forces are in units of thermal energy per lattice area. With positive sign for repulsion and wall spacing measured in bonds, the limits are

$$
d^3\big(\mathcal F_{++},\mathcal F_{+-},\mathcal F_{\mathrm{per}}\big)(d+1/2)
  \longrightarrow 2(-a_+,a_-,-a_p), \qquad 0<a_+<a_-,\quad a_p>0 .
$$

Proposition 3 treats fixed walls at every finite ferromagnetic coupling. The order bounds of Theorem 1 use two spatial estimates. The limits also require convergence and screening of noisy observations. Sections 4 and 5 give two ways to obtain those inputs using recent preprints. Propositions 4 and 5 give sufficient conditions for nonuniform walls to have the hard-wall limits. The values of the constants and of the critical coupling are left open.

Figure 2 on page 23 shows the reflected tetrahedron used to exclude equality. Figure 1 on page 12 shows why every target separation is attainable. If the plate coordinates on the second lattice are 0 and m, the two boxes extend inward by s bonds each. Their facing layers are k = m − 2s bonds apart.

Section 7.2 and reference [19] identify the [Lean proof companion](Lean/README.md), [version 0.3.0](https://github.com/huebner21/ising-critical-casimir/tree/9e706114ef87f3b71b978be645431c014ef38cfc/Lean). [CubicOrder](Lean/Casimir/CubicOrder.lean) treats the four order bounds separately from convergence. [StrictFilm](Lean/Casimir/StrictFilm.lean) treats the limiting ratio under explicit hypotheses including the lower bound for a slab. The formalization covers selected implications. The bulk results, the choice of test functions, and the realization of the slab estimates in the lattice model remain in the written argument.

## Reproduce the checks

Use a TeX Live installation with newpx, TikZ and the other standard packages listed at the top of the source. From this directory run the following commands.

```sh
(cd Paper && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=rebuild main.tex || exit 1; done)
python3 Checks/check.py | diff -u Checks/check.log -
python3 Checks/screen.py | diff -u Checks/screen.log -
python3 Checks/midpoint.py | diff -u Checks/midpoint.log -
python3 Checks/folded.py | diff -u Checks/folded.log -
python3 Checks/slab.py | diff -u Checks/slab.log -
```

Both figures and the bibliography are in the source. The five Python scripts use only the standard library, version 3.10 or later. The first compares exact integers and fractions for free transverse sections of size 1×1, 1×3, 2×2 and 2×3, with exp(2K) equal to 2, 3 or 7. Wall tests run over separations 1 through 30. They include the product curvature, two flip inequalities and spatially varying surface parameters at the stated threshold. For sections with up to four sites the script also checks a direct four-layer periodic enumeration against a transfer trace, log convexity and pressure doubling. All 11,004 comparisons passed. These checks address finite systems only.

The [midpoint check](Checks/midpoint.py) independently verifies 620 midpoint normalizations and 600 consecutive comparisons by integer and rational arithmetic, including equality for a single site and for zero coupling. See [the recorded output](Checks/midpoint.log).

The [folded-box check](Checks/folded.py) uses 11,700 endpoint tables for one-dimensional chains in fields, 1,040 mixed-moment and cumulant checks, and 20 comparisons of real fields with pins. See the [output](Checks/folded.log). It tests the finite algebra of Section 3.2 and Appendix A. It cannot certify either the estimates for growing patches or the infinite-volume conclusions.

The [slab check](Checks/slab.py) enumerates a free two-by-five strip at four couplings. It verifies the four-patch cumulant identity, 196 mixed-power signs, the field comparison and the Markov factorization for the three-layer central slab. See the [exact ratios](Checks/slab.log).

The [screening example](Checks/screen.py) computes the four-spin counterexample to a pointwise conditioning shortcut in Section 5.4. It then verifies 34,992 odds bounds, 62,208 oscillation inequalities and 972 averaged increment bounds exactly on 243 posterior laws of a six-site rectangle. The [saved output](Checks/screen.log) records the exact fractions. The local likelihood values in these finite tests do not represent a continuum limit.

The [Lean guide](Lean/README.md) distinguishes checked implications from inputs about the physical model. See also [attribution](NOTICE.md) and [licensing](LICENSE.md).

The manuscript, original figures and explanatory text are available under CC BY 4.0. The original code uses Apache 2.0. See [the license terms](LICENSE.md).
