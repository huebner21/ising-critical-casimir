import Casimir.Data
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Layer correlations and period doubling

The input is a finite transfer matrix with a specified positive eigenpair.
Algebraic identities are proved directly, including the trace at twice
the separation and the likelihood ratios for particular layer pins.
-/

noncomputable section
namespace Casimir.Data
open Finset

variable {X : Type*} [Fintype X]

/-- Row kernel from a positive eigenpair of a transfer matrix. -/
def kernel (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => T x y * ψ y / (l * ψ x)

omit [Fintype X] in
theorem kernel_nonneg (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (hψ : ∀ x, 0 < ψ x) (hl : 0 < l)
    (x y : X) : 0 ≤ kernel T ψ l x y :=
  div_nonneg (mul_nonneg (hT x y) (hψ y).le) (mul_pos hl (hψ x)).le

theorem kernel_stochastic (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hψ : ∀ x, 0 < ψ x) (hl : 0 < l)
    (he : ∀ x, ∑ y, T x y * ψ y = l * ψ x) (x : X) :
    ∑ y, kernel T ψ l x y = 1 := by
  simp only [kernel, Matrix.of_apply, div_eq_mul_inv, ← sum_mul, he]
  rw [← div_eq_mul_inv]
  exact div_self (mul_pos hl (hψ x)).ne'

variable [DecidableEq X]

theorem kernel_power (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hψ : ∀ x, 0 < ψ x) (hl : 0 < l) (n : ℕ) (x y : X) :
    (kernel T ψ l ^ n) x y = (T ^ n) x y * ψ y / (l ^ n * ψ x) := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [(hψ x).ne']
    · simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ T, Matrix.mul_apply, Matrix.mul_apply, sum_mul, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [ih]
    simp only [kernel, Matrix.of_apply, pow_succ l]
    have hx := hψ x
    have hz := hψ z
    field_simp

theorem balance_power (P : Matrix X X ℝ) (π : X → ℝ)
    (h : ∀ x y, π x * P x y = π y * P y x) (n : ℕ) (x y : X) :
    π x * (P ^ n) x y = π y * (P ^ n) y x := by
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst y
      rfl
    · simp [hxy, Ne.symm hxy]
  | succ n ih =>
    conv_lhs => rw [pow_succ, Matrix.mul_apply, mul_sum]
    conv_rhs => rw [pow_succ', Matrix.mul_apply, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [← mul_assoc, ih, mul_right_comm, h z y, mul_assoc]

theorem rows_power (P : Matrix X X ℝ) (h : ∀ x, ∑ y, P x y = 1)
    (n : ℕ) (x : X) : ∑ y, (P ^ n) x y = 1 := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, h, mul_one, ih]

theorem invariant (P : Matrix X X ℝ) (π : X → ℝ)
    (h : ∀ x y, π x * P x y = π y * P y x)
    (hs : ∀ x, ∑ y, P x y = 1) (n : ℕ) (y : X) :
    ∑ x, π x * (P ^ n) x y = π y := by
  calc
    _ = ∑ x, π y * (P ^ n) y x := by
      exact sum_congr rfl fun x _ => balance_power P π h n x y
    _ = _ := by rw [← mul_sum, rows_power P hs, mul_one]

/-- Stationary joint density of layers at separation n, relative to their product. -/
def density (P : Matrix X X ℝ) (π : X → ℝ) (n : ℕ) (z : X × X) :=
  (P ^ n) z.1 z.2 / π z.2

theorem density_normalized (P : Matrix X X ℝ) (π : X → ℝ)
    (hp : ∀ x, 0 < π x) (hm : ∑ x, π x = 1) (hs : ∀ x, ∑ y, P x y = 1) (n : ℕ) :
    ∑ z, prod π π z * density P π n z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [prod, density, mul_assoc, mul_div_cancel₀ _ (hp _).ne', ← mul_sum,
    rows_power P hs, mul_one, hm]

/-- The factor 2 in the period follows solely from detailed balance. -/
theorem trace_double (P : Matrix X X ℝ) (π : X → ℝ) (hp : ∀ x, 0 < π x)
    (h : ∀ x y, π x * P x y = π y * P y x) (n : ℕ) :
    sqMoment (prod π π) (density P π n) = (P ^ (2*n)).trace := by
  rw [sqMoment, Fintype.sum_prod_type, two_mul, pow_add, Matrix.trace]
  apply sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro y _
  simp only [prod, density]
  have hy := hp y
  field_simp
  nlinarith [congrArg (fun z => z * (P ^ n) x y) (balance_power P π h n x y)]

omit [Fintype X] [DecidableEq X] in
theorem kernel_balance (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hψ : ∀ x, 0 < ψ x) (hl : 0 < l) (ht : ∀ x y, T x y = T y x)
    (x y : X) :
    ψ x ^ 2 * kernel T ψ l x y = ψ y ^ 2 * kernel T ψ l y x := by
  simp only [kernel, Matrix.of_apply]
  rw [ht x y]
  have hx := hψ x
  have hy := hψ y
  field_simp

theorem layer_ratio (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hψ : ∀ x, 0 < ψ x) (hl : 0 < l) (n : ℕ) (x y : X) :
    density (kernel T ψ l) (fun u => ψ u ^ 2) n (x,y) =
      (T ^ n) x y / (l ^ n * ψ x * ψ y) := by
  simp only [density, kernel_power T ψ l hψ hl]
  have hx := hψ x
  have hy := hψ y
  field_simp

theorem normalized_trace (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hψ : ∀ x, 0 < ψ x) (hl : 0 < l) (n : ℕ) :
    (kernel T ψ l ^ n).trace = (T ^ n).trace / l ^ n := by
  rw [Matrix.trace, Matrix.trace, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  simp only [Matrix.diag_apply, kernel_power T ψ l hψ hl]
  have hx := hψ x
  field_simp

/-- The order-two density moment equals the normalized periodic partition
function with period twice the plate separation. -/
theorem periodic_moment (T : Matrix X X ℝ) (ψ : X → ℝ) (l : ℝ)
    (hψ : ∀ x, 0 < ψ x) (hl : 0 < l) (ht : ∀ x y, T x y = T y x)
    (n : ℕ) :
    let π := fun x => ψ x ^ 2
    sqMoment (prod π π) (density (kernel T ψ l) π n) =
      (T ^ (2*n)).trace / l ^ (2*n) := by
  dsimp only
  rw [trace_double _ _ (fun x => pow_pos (hψ x) _) (kernel_balance T ψ l hψ hl ht),
    normalized_trace T ψ l hψ hl]

end Casimir.Data
