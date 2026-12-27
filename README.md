# Critical Casimir forces in three-dimensional Ising films

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527) · 27 December 2026

[Read the paper](Paper/Casimir.pdf) · [LaTeX source](Paper/main.tex) · [Lean guide](Lean/README.md) · [Exact finite checks](Checks/check.py)

Simulations put the ratio of repulsion to attraction near seven. The paper proves a lower bound of **4/3 on the limiting ratio** in the critical three-dimensional Ising film. Section 3.2 folds a film with opposite walls about its middle layer. Writing R for repulsion and A for attraction in magnitude, the resulting inequality at every finite ferromagnetic coupling is

$$ R_d-A_d\ \ge\ R_{2d}+R_{2d+1}. $$

The theorem gives a strict relative margin at every separation at criticality. The factor 4/3 applies to the large-distance limit. It does not estimate the best constant at finite separation.

The signed forces are in units of thermal energy per lattice area. With positive sign for repulsion and wall spacing measured in bonds, the limits are

$$
d^3\big(\mathcal F_{++},\mathcal F_{+-},\mathcal F_{\mathrm{per}}\big)(d+1/2)
  \longrightarrow 2(-a_+,a_-,-a_p), \qquad 0<a_+<a_-,\quad a_p>0 .
$$

Proposition 3 treats fixed walls at every finite ferromagnetic coupling. The order bounds of Theorem 1 use two spatial estimates. The limits also require convergence and screening of noisy observations. Sections 4 and 5 give two ways to obtain those inputs using recent preprints. Propositions 4 and 5 give sufficient conditions for nonuniform walls to have the hard-wall limits. The values of the constants and of the critical coupling are left open.

Figure 1 on page 11 shows why every target separation is attainable. If the plate coordinates on the second lattice are 0 and m, the two boxes extend inward by s bonds each. Their facing layers are k = m − 2s bonds apart.

Section 7.1 and reference [19] identify the [Lean proof companion](Lean/README.md), version 0.2.0. Its [midpoint module](Lean/Casimir/Midpoint.lean) proves the numerical bound under explicit hypotheses. This is a partial formalization.

## Reproduce the checks

Use a TeX Live installation with newpx, TikZ and the other standard packages listed at the top of the source. From this directory run the following commands.

```sh
(cd Paper && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=rebuild main.tex || exit 1; done)
python3 Checks/check.py | diff -u Checks/check.log -
python3 Checks/screen.py | diff -u Checks/screen.log -
python3 Checks/midpoint.py | diff -u Checks/midpoint.log -
```

The figure and bibliography are in the source. The three Python scripts use only the standard library, version 3.10 or later. The first compares exact integers and fractions for free transverse sections of size 1×1, 1×3, 2×2 and 2×3, with exp(2K) equal to 2, 3 or 7. Wall tests run over separations 1 through 30. They include the product curvature, two flip inequalities and spatially varying surface parameters at the stated threshold. For sections with up to four sites the script also checks a direct four-layer periodic enumeration against a transfer trace, log convexity and pressure doubling. All 11,004 comparisons passed. These checks address finite systems only.

The [midpoint check](Checks/midpoint.py) independently verifies 620 midpoint normalizations and 600 consecutive comparisons by integer and rational arithmetic, including equality for a single site and for zero coupling. See [the recorded output](Checks/midpoint.log).

The [screening example](Checks/screen.py) computes the four-spin counterexample to a pointwise conditioning shortcut in Section 5.4. It then verifies 34,992 odds bounds, 62,208 oscillation inequalities and 972 averaged increment bounds exactly on 243 posterior laws of a six-site rectangle. The [saved output](Checks/screen.log) records the exact fractions. The local likelihood values in these finite tests do not represent a continuum limit.

The [Lean guide](Lean/README.md) distinguishes checked implications from inputs about the physical model. See also [attribution](NOTICE.md) and [licensing](LICENSE.md).

The manuscript, original figure and explanatory text are available under CC BY 4.0. The original code uses Apache 2.0. See [the license terms](LICENSE.md).
