import Casimir.Midpoint
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# From mixed moments to a gap for exponential moments

At each fixed scale the spins on the patches have a finite joint law.
The input here is the sign of the mixed power covariances, including the
zeros from spin flips. We expand one exponential at a time.
-/

noncomputable section
namespace Casimir.ExpGap
open Finset Casimir.Screen

variable {Ω : Type*} [Fintype Ω]

/-- Covariance for a finite law, using the expectation convention of `Screen`. -/
def cov (p f g : Ω → ℝ) : ℝ := pair p f g - avg p f * avg p g

private theorem cov_comm (p f g : Ω → ℝ) : cov p f g = cov p g f := by
  simp only [cov, pair, mul_comm (avg p f) (avg p g), mul_comm (f _) (g _)]

/-- Finite expectations commute with the convergent Taylor series, even for
signed observables. -/
theorem cov_exp_series (p f g : Ω → ℝ) :
    HasSum (fun i : ℕ => cov p (fun x => f x ^ i) g / i.factorial)
      (cov p (fun x => Real.exp (f x)) g) := by
  have av (q : Ω → ℝ) :
      HasSum (fun i : ℕ => avg q (fun x => f x ^ i) / i.factorial)
        (avg q (fun x => Real.exp (f x))) := by
    simp only [avg, sum_div, mul_div_assoc, Real.exp_eq_exp_ℝ]
    exact hasSum_sum fun x _ => (NormedSpace.expSeries_div_hasSum_exp (f x)).mul_left (q x)
  have hp (a : Ω → ℝ) : pair p a g = avg (fun x => p x * g x) a := by
    simp only [pair, avg, mul_comm (a _) (g _), mul_assoc]
  simpa only [cov, hp, sub_div, div_mul_eq_mul_div] using
    (av (fun x => p x * g x)).sub ((av p).mul_right (avg p g))

private theorem exp_left {p f g : Ω → ℝ}
    (h : ∀ i : ℕ, cov p (fun x => f x ^ i) g ≤ 0) :
    cov p (fun x => Real.exp (f x)) g ≤ cov p (fun x => f x ^ 2) g / 2 := by
  have ht := le_hasSum (cov_exp_series p f g).neg 2 (fun i _ =>
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (h i) (Nat.cast_nonneg _)))
  simpa [Nat.factorial] using ht

/-- Keeping the quadratic term in each variable costs exactly `1 / (2! * 2!)`. -/
theorem exp_le_quarter {p U D : Ω → ℝ}
    (h : ∀ i j : ℕ, cov p (fun x => U x ^ i) (fun x => D x ^ j) ≤ 0) :
    cov p (fun x => Real.exp (U x)) (fun x => Real.exp (D x)) ≤
      1 / 4 * cov p (fun x => U x ^ 2) (fun x => D x ^ 2) := by
  have hd (i : ℕ) :
      cov p (fun x => U x ^ i) (fun x => Real.exp (D x)) ≤
        cov p (fun x => U x ^ i) (fun x => D x ^ 2) / 2 := by
    rw [cov_comm, cov_comm p (fun x => U x ^ i)]
    apply exp_left
    intro j
    rw [cov_comm]
    exact h i j
  have hu := exp_left (fun i => (hd i).trans (div_nonpos_of_nonpos_of_nonneg
    (h i 2) (by norm_num)))
  linarith only [hu, hd 2]

/-- The strict mixed fourth-moment deficit gives a uniform exponential deficit. -/
theorem exp_gap {p U D : Ω → ℝ} {c : ℝ}
    (h : ∀ i j : ℕ, cov p (fun x => U x ^ i) (fun x => D x ^ j) ≤ 0)
    (h₂ : cov p (fun x => U x ^ 2) (fun x => D x ^ 2) ≤ -8 * c) :
    cov p (fun x => Real.exp (U x)) (fun x => Real.exp (D x)) ≤ -2 * c := by
  linarith only [exp_le_quarter h, h₂]

end Casimir.ExpGap
