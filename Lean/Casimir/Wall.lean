import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two terminal layers of a finite film

We use the equivalent exponential form of the single-site log-ratio bound.
For the curvature proof, the hypotheses are monotonicity of the insertion
functions and association of the endpoint law of the physical bridge.
The two faces may differ. No matrix eigenvectors are needed.
-/
noncomputable section
namespace Casimir.Wall
open Finset

/-- Ratio of the sums for a single spin in fields x+K and x−K after
multiplying numerator and denominator by the same positive factor. -/
def ratio (K x : ℝ) :=
  (Real.exp (2*K) * Real.exp (2*x) + 1) / (Real.exp (2*K) + Real.exp (2*x))

def b (K x : ℝ) := Real.log (ratio K x) / 2

theorem ratio_pos (K x : ℝ) : 0 < ratio K x := by unfold ratio; positivity

theorem ratio_eq (K x : ℝ) :
    ratio K x = (Real.exp (x+K) + Real.exp (-(x+K))) /
      (Real.exp (x-K) + Real.exp (-(x-K))) := by
  have hn : Real.exp (x+K) * (Real.exp (x+K) + Real.exp (-(x+K))) =
      Real.exp (2*K) * Real.exp (2*x) + 1 := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
    congr 2
    ring
  have hd : Real.exp (x+K) * (Real.exp (x-K) + Real.exp (-(x-K))) =
      Real.exp (2*K) + Real.exp (2*x) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_comm]
    congr 2 <;> ring
  unfold ratio
  rw [← hn, ← hd, mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem monotone_ratio {K : ℝ} (hK : 0 ≤ K) : Monotone (ratio K) := by
  intro x y h
  have hv : Real.exp (2*x) ≤ Real.exp (2*y) := Real.exp_le_exp.mpr (by linarith)
  have hk : 1 ≤ Real.exp (2*K) := Real.one_le_exp_iff.mpr (by linarith)
  have ht := mul_nonneg (sub_nonneg.mpr hv)
    (sub_nonneg.mpr (one_le_pow₀ hk (n := 2)))
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem monotone_b {K : ℝ} (hK : 0 ≤ K) : Monotone (b K) := by
  intro x y h
  exact div_le_div_of_nonneg_right (Real.log_le_log (ratio_pos _ _) (monotone_ratio hK h))
    (by norm_num)

theorem b_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : b K x ≤ K := by
  unfold b
  rw [div_le_iff₀ (by norm_num), Real.log_le_iff_le_exp (ratio_pos _ _), mul_comm K]
  have hk : 1 ≤ Real.exp (2*K) := Real.one_le_exp_iff.mpr (by linarith)
  unfold ratio
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- D is the sum of |Jij−K| at the flipped site and S the sum of Jij.
Both comparisons are local and allow arbitrary spatial variation. -/
theorem threshold {K h D S : ℝ} (hK : 0 ≤ K)
    (hh : D + b K (max (5*K) (K+D+S)) ≤ h) :
    b K (5*K) ≤ h-D ∧ b K (h+S) ≤ h-D := by
  constructor
  · exact (monotone_b hK (le_max_left _ _)).trans (by linarith)
  · by_cases h0 : h ≥ D+K
    · exact (b_le hK _).trans (by linarith)
    · apply (monotone_b hK (le_max_of_le_right (show h+S ≤ K+D+S by linarith))).trans
      linarith

variable {X : Type*} [Fintype X]

/-- Summing over the other spins retains the exponential comparison. -/
theorem mixed_flip (w x : X → ℝ) {K H u : ℝ}
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ≤ H) (hu : b K H ≤ u) :
    ∑ i, w i * (Real.exp (x i+K) + Real.exp (-(x i+K))) ≤
      Real.exp (2*u) * ∑ i, w i * (Real.exp (x i-K) + Real.exp (-(x i-K))) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hx' := (monotone_b hK (hx i)).trans hu
  unfold b at hx'
  have he := (Real.log_le_iff_le_exp (ratio_pos K (x i))).mp
    (show Real.log (ratio K (x i)) ≤ 2*u by linarith)
  rw [ratio_eq, div_le_iff₀ (by positivity)] at he
  exact (mul_le_mul_of_nonneg_left he (hw i)).trans_eq (by ring)

/-- Endpoint-weighted partition sum. -/
def Z (M : Matrix X X ℝ) (L R : X → ℝ) :=
  ∑ x, ∑ y, L x * M x y * R y

def stepL (T : Matrix X X ℝ) (L : X → ℝ) (x : X) := ∑ i, L i * T i x
def stepR (T : Matrix X X ℝ) (R : X → ℝ) (y : X) := ∑ i, T y i * R i

theorem step_left (T M : Matrix X X ℝ) (L R : X → ℝ) :
    Z M (stepL T L) R = Z (T * M) L R := by
  unfold Z stepL
  simp only [Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

theorem step_right (T M : Matrix X X ℝ) (L R : X → ℝ) :
    Z M L (stepR T R) = Z (M * T) L R := by
  unfold Z stepR
  simp only [Matrix.mul_apply, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

theorem both_steps [DecidableEq X] (T : Matrix X X ℝ) (L R : X → ℝ) (d : ℕ) :
    Z (T^d) (stepL T L) (stepR T R) = Z (T^(d+2)) L R := by
  rw [step_left, ← pow_succ', step_right, ← pow_succ]

variable [Preorder X]

/-- FKG on the endpoint marginal of the bridge, written without normalization.
Only comparisons for decreasing functions at the two ends are used. -/
def Associated (M : Matrix X X ℝ) (L R : X → ℝ) : Prop :=
  ∀ (f g : X → ℝ), Antitone f → Antitone g →
    Z M (fun x => L x * f x) R * Z M L (fun x => R x * g x) ≤
      Z M L R * Z M (fun x => L x * f x) (fun x => R x * g x)

/-- A ratio test for an endpoint potential. -/
def Decreasing (A B : X → ℝ) : Prop := Antitone (fun x => B x / A x)

/-- Same signs. FKG with two decreasing insertions yields log-convexity. -/
theorem like_curvature [DecidableEq X] (T : Matrix X X ℝ) (L R : X → ℝ) (d : ℕ)
    (hL : ∀ x, 0 < L x) (hR : ∀ x, 0 < R x)
    (ha : Associated (T^d) L R)
    (hf : Decreasing L (stepL T L)) (hg : Decreasing R (stepR T R)) :
    Z (T^(d+1)) L R ^ 2 ≤ Z (T^d) L R * Z (T^(d+2)) L R := by
  have h := ha _ _ hf hg
  simp only [mul_div_cancel₀ _ (hL _).ne', mul_div_cancel₀ _ (hR _).ne'] at h
  rw [both_steps, step_left, ← pow_succ', step_right, ← pow_succ] at h
  simpa only [sq] using h

/-- Opposite signs. FKG with a negated second insertion yields log-concavity. -/
theorem opposite_curvature [DecidableEq X] (T : Matrix X X ℝ) (L R : X → ℝ) (d : ℕ)
    (hL : ∀ x, 0 < L x) (hR : ∀ x, 0 < R x)
    (ha : Associated (T^d) L R)
    (hf : Decreasing L (stepL T L)) (hg : Monotone (fun y => stepR T R y / R y)) :
    Z (T^d) L R * Z (T^(d+2)) L R ≤ Z (T^(d+1)) L R ^ 2 := by
  have h := ha _ (fun y => -(stepR T R y / R y)) hf
    (fun _ _ hle => neg_le_neg (hg hle))
  simp only [mul_neg, mul_div_cancel₀ _ (hL _).ne', mul_div_cancel₀ _ (hR _).ne'] at h
  have hh (A : X → ℝ) :
      Z (T^d) A (fun x => -stepR T R x) = -Z (T^d) A (stepR T R) := by
    simp only [Z, mul_neg, sum_neg_distrib]
  rw [hh, hh, both_steps, step_left, ← pow_succ', step_right, ← pow_succ] at h
  linarith

end Casimir.Wall
