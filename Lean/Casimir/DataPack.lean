import Casimir.Data

/-!
# Positive information cost from separated correlated blocks

The partition function upper and lower bounds use the same second
moment throughout. Relative control on assignments, as supplied by the
shell argument, is required. No costly truncation in the block variables
or dependence on the number of admissible spin labels is needed.
-/

noncomputable section
namespace Casimir.Data
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

/-- Squared-density moment using joint and reference masses. -/
def cost (P Q : X → ℝ) : ℝ := ∑ x, P x ^ 2 / Q x

theorem cost_eq_sqMoment (P Q : X → ℝ) (hQ : ∀ x, 0 < Q x) :
    cost P Q = sqMoment Q (fun x => P x / Q x) := by
  apply sum_congr rfl
  intro x _
  have := hQ x
  field_simp

/-- A centered score with second moment one under Q and mean at least
c under P guarantees a factor 1+c² in the squared-density moment. -/
theorem score_bound (P Q F : X → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ x, 0 < Q x) (hQ1 : ∑ x, Q x = 1) (hP1 : ∑ x, P x = 1)
    (hf0 : ∑ x, Q x * F x = 0) (hf1 : ∑ x, Q x * F x ^ 2 = 1)
    (hcov : c ≤ ∑ x, P x * F x) : 1 + c ^ 2 ≤ cost P Q := by
  calc
    _ ≤ ∑ x, (2 * P x + 2*c * (P x * F x) - Q x -
        2*c * (Q x * F x) - c^2 * (Q x * F x ^ 2)) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hP1, hQ1, hf0, hf1]
      nlinarith
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [le_div_iff₀ (hQ x)]
      nlinarith [sq_nonneg (P x - Q x * (1+c * F x))]

/-- Product expectation of a separable test. -/
theorem prod_expectation (p U : X → ℝ) (q V : Y → ℝ) :
    ∑ z, prod p q z * prod U V z = (∑ x, p x * U x) * ∑ y, q y * V y := by
  rw [← prod_sum (fun x => p x * U x) (fun y => q y * V y)]
  apply sum_congr rfl
  intro z _
  unfold prod
  ring

/-- Specialization to the product of two standardized spin sums. -/
theorem pair_cost (p U : X → ℝ) (q V : Y → ℝ) (P : X × Y → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1) (hP1 : ∑ z, P z = 1)
    (hu : ∑ x, p x * U x = 0)
    (hu2 : ∑ x, p x * U x ^ 2 = 1) (hv2 : ∑ y, q y * V y ^ 2 = 1)
    (hcov : c ≤ ∑ z, P z * prod U V z) :
    1 + c ^ 2 ≤ cost P (prod p q) := by
  refine score_bound P (prod p q) (prod U V) hc
    (fun z => mul_pos (hp z.1) (hq z.2)) ?_ hP1 ?_ ?_ hcov
  · rw [prod_sum, hp1, hq1, one_mul]
  · rw [prod_expectation, hu, zero_mul]
  · have hh (z : X × Y) : prod U V z ^ 2 =
        prod (fun x => U x ^ 2) (fun y => V y ^ 2) z := mul_pow _ _ _
    simp only [hh, prod_expectation, hu2, hv2, one_mul]

/-- Joint probability loses at most one shell factor a. The product
reference gains at most two such factors, one from each marginal. -/
theorem shell_bound (P Q P' Q' : X → ℝ) {a b : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hP : ∀ x, 0 ≤ P x)
    (_hQ : ∀ x, 0 < Q x) (hQ' : ∀ x, 0 < Q' x)
    (hlo : ∀ x, a * P x ≤ P' x) (hhi : ∀ x, Q' x ≤ b * Q x) :
    a ^ 2 / b * cost P Q ≤ cost P' Q' := by
  unfold cost
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ = (a * P x) ^ 2 / (b * Q x) := by rw [mul_pow, div_mul_div_comm]
    _ ≤ _ := by
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (mul_nonneg ha.le (hP x)) (hlo x) 2)
        (hQ' x) (hhi x)

theorem conditional_pair (P : X × Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (P' : X × Y → ℝ) (p' : X → ℝ) (q' : Y → ℝ) (ε : ℝ)
    (hP : ∀ z, 0 ≤ P z) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hp' : ∀ x, 0 < p' x) (hq' : ∀ y, 0 < q' y)
    (hlo : ∀ z, Real.exp (-ε) * P z ≤ P' z)
    (hu : ∀ x, p' x ≤ Real.exp ε * p x) (hv : ∀ y, q' y ≤ Real.exp ε * q y) :
    Real.exp (-4 * ε) * cost P (prod p q) ≤ cost P' (prod p' q') := by
  have hh : Real.exp (-4 * ε) = Real.exp (-ε) ^ 2 / (Real.exp ε * Real.exp ε) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [hh]
  refine shell_bound P (prod p q) P' (prod p' q') (Real.exp_pos _) (by positivity)
    hP (fun z => mul_pos (hp z.1) (hq z.2)) (fun z => mul_pos (hp' z.1) (hq' z.2))
    hlo ?_
  intro z
  exact (mul_le_mul (hu z.1) (hv z.2) (hq' z.2).le
    (mul_pos (Real.exp_pos _) (hp z.1)).le).trans_eq (by unfold prod; ring)

/-- Decompose the enlarged likelihood ratio along a conditioning history x. -/
theorem reveal (P Q : X → ℝ) (A B : X → I → ℝ) {d : ℝ}
    (hQ : ∀ x, 0 < Q x) (hc : ∀ x, d ≤ cost (A x) (B x)) :
    d * cost P Q ≤ cost (fun z : X × I => P z.1 * A z.1 z.2)
      (fun z => Q z.1 * B z.1 z.2) := by
  unfold cost
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ ≤ cost (A x) (B x) * (P x ^ 2 / Q x) :=
      mul_le_mul_of_nonneg_right (hc x) (div_nonneg (sq_nonneg _) (hQ x).le)
    _ = _ := by
      unfold cost
      rw [mul_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_pow, div_mul_div_comm]

/-- Packing k pairs. The premise for each increment is supplied by
pair_cost, conditional_pair and reveal. -/
theorem pack (S : ℕ → ℝ) (k : ℕ) (c ε : ℝ) (h0 : 1 ≤ S 0)
    (hn : ∀ j < k, Real.exp (-4 * ε) * (1 + c ^ 2) * S j ≤ S (j+1)) :
    k * (Real.log (1+c^2) - 4*ε) ≤ Real.log (S k) := by
  have hi : Real.exp (-4 * ε) * (1+c^2) = Real.exp (Real.log (1+c^2) - 4*ε) := by
    rw [sub_eq_neg_add, neg_mul, Real.exp_add, Real.exp_log (by positivity)]
  have h : Real.exp (Real.log (1+c^2) - 4*ε) ^ k ≤ S k := by
    induction k with
    | zero => simpa only [pow_zero]
    | succ k ih =>
      rw [pow_succ']
      nth_rw 1 [← hi]
      exact (mul_le_mul_of_nonneg_left (ih fun j hj => hn j (Nat.lt_succ_of_lt hj))
        (by positivity)).trans (hn k (Nat.lt_succ_self _))
  rw [← Real.exp_nat_mul] at h
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h

end Casimir.Data
