import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Quantitative variance loss and the hard-pin product. The order comparisons
on conditional variances and normalized partition functions are inputs.
All finite laws, sizes and Taylor scales are quantified independently.
-/
namespace Casimir.Strict
noncomputable section

/-- Conditional means m and conditional variances v indexed by the second
block. The second block's normalized sum is z. -/
theorem variance_loss {ι : Type*} [Fintype ι] (p m v z : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hz : ∑ i, p i * z i ^ 2 = 1)
    (hu : ∑ i, p i * (v i + m i ^ 2) = 1)
    {c low : ℝ} (hc : 0 ≤ c)
    (hcor : c ≤ ∑ i, p i * (m i * z i))
    (hmin : ∀ i, low ≤ v i) : low ≤ 1 - c ^ 2 := by
  have h : (∑ i, p i * (low + 2*c*(m i*z i) - c^2*z i^2)) ≤
      ∑ i, p i * (v i + m i ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp i)
    nlinarith [hmin i, sq_nonneg (m i - c*z i)]
  simp_rw [show ∀ i, p i * (low + 2*c*(m i*z i) - c^2*z i^2) =
    p i * low + (2*c)*(p i * (m i*z i)) - c^2*(p i * z i^2) from fun i ↦ by ring] at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h1,
    ← Finset.mul_sum, ← Finset.mul_sum, hz, hu] at h
  nlinarith [mul_le_mul_of_nonneg_left hcor hc]

private theorem tail (x : ℝ) :
    HasSum (fun n : ℕ ↦ x^(2*(n+2)) / ((2*(n+2)).factorial : ℝ))
      (Real.cosh x - (1 + x^2/2)) := by
  have h := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_cosh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 1; norm_num [Nat.factorial]

private theorem term_nonneg (x : ℝ) (i : ℕ) :
    0 ≤ x^(2*i) / ((2*i).factorial : ℝ) := by
  rw [pow_mul]
  positivity

theorem cosh_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    1 + t^2*x^2/2 ≤ Real.cosh (t*x) ∧
    Real.cosh (t*x) ≤ 1 + t^2*x^2/2 + t^4 * Real.cosh x := by
  have hl : 0 ≤ Real.cosh (t*x) - (1+(t*x)^2/2) :=
    hasSum_le (fun i ↦ term_nonneg (t*x) (i+2)) hasSum_zero (tail (t*x))
  have hh : Real.cosh (t*x) - (1+(t*x)^2/2) ≤
      t^4 * (Real.cosh x - (1+x^2/2)) := by
    refine hasSum_le (fun i ↦ ?_) (tail (t*x)) ((tail x).mul_left (t^4))
    rw [mul_pow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ht ht' (by omega)) (term_nonneg _ _)
  have he := mul_nonneg (pow_nonneg ht 4) (show (0:ℝ) ≤ 1+x^2/2 by positivity)
  constructor <;> nlinarith only [hl,hh,he]

/-- Difference of two independent copies is encoded by a law p and
a difference variable X. The second moment is twice the variance. -/
theorem integrated {ι : Type*} [Fintype ι] (p X : ι → ℝ) {v t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hv : ∑ i, p i * X i^2 = 2*v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1+t^2*v ≤ ∑ i, p i * Real.cosh (t * X i) ∧
    (∑ i, p i * Real.cosh (t * X i)) ≤
      1+t^2*v + t^4 * ∑ i, p i * Real.cosh (X i) := by
  have he : 1 + t^2*v = ∑ i, (p i + t^2/2 * (p i * X i ^ 2)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, h1]
    ring
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_le_mul_of_nonneg_left (cosh_bounds ht ht' (X i)).1 (hp i)]
  · apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_le_mul_of_nonneg_left (cosh_bounds ht ht' (X i)).2 (hp i)]

theorem log_gap {C c t M num den v : ℝ} (hc : 0 < C) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hsmall : t^2 * M ≤ c^2 / 2)
    (hvar : v ≤ 1 - c^2) (hl : 1+t^2 ≤ den)
    (hu : num ≤ 1+t^2*v + t^4*M)
    (hpin : C*den ≤ num) : c^2*t^2/4 ≤ -Real.log C := by
  have h₁ := mul_le_mul_of_nonneg_left hl hc.le
  have h₂ := mul_le_mul_of_nonneg_left hvar (sq_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_left hsmall (sq_nonneg t)
  have h : (c^2*t^2/4) * (1+t^2) ≤ c^2*t^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (show t^2 ≤ 1 by nlinarith) (show 0 ≤ c^2*t^2 by positivity)]
  have he : c^2*t^2/4 ≤ 1-C := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1+t^2 by positivity)
    nlinarith only [h, h₁, h₂, h₃, hu, hpin]
  linarith [Real.log_le_sub_one_of_pos hc]

/-- The submodular product inequality gives convexity of the *difference*
of the signed residuals. -/
theorem product_convex {a b c : ℝ} (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (h : a*c ≤ b^2) :
    -Real.log b - (-Real.log c) ≤ -Real.log a - (-Real.log b) := by
  have hh := Real.log_le_log (mul_pos ha hc) h
  rw [Real.log_mul ha.ne' hc.ne', Real.log_pow] at hh
  push_cast at hh
  linarith

end
end Casimir.Strict
