import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparing finite information between layers

All statements concern finite real weights. A test-function form of the
order-two information inequality permits a comparison without any estimate
on the smallest atom of a label law. The posterior functions on receiving
spin configurations are the weights after integrating the independent
observation noises. The analytic estimates on those functions are inputs.
-/
noncomputable section

namespace Casimir.Data
open Finset

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- The squared density moment, before applying the logarithm. -/
def sqMoment (q r : X → ℝ) : ℝ := ∑ x, q x * r x ^ 2

theorem sqMoment_ge_one (q r : X → ℝ)
    (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    (hr : ∑ x, q x * r x = 1) : 1 ≤ sqMoment q r := by
  calc
    1 = ∑ x, (2 * (q x * r x) - q x) := by
      rw [sum_sub_distrib, ← mul_sum, hr, h1]
      norm_num
    _ ≤ sqMoment q r := by
      apply sum_le_sum
      intro x _
      nlinarith [mul_nonneg (hq x) (sq_nonneg (r x - 1))]

/-- A single restored patch. The hypotheses are two conditional probability
laws with a pointwise upper bound on the likelihood ratio. -/
theorem patch_bound (p q : X → ℝ) {B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hb : ∀ x, p x ≤ B * q x) :
    1 ≤ ∑ x, p x ^ 2 / q x ∧ ∑ x, p x ^ 2 / q x ≤ B := by
  constructor
  · have h := sqMoment_ge_one q (fun x => p x / q x) (fun x => (hq x).le)
      hq1 (by simpa only [mul_div_cancel₀ _ (hq _).ne'] using hp1)
    refine h.trans_eq ?_
    apply sum_congr rfl
    intro x _
    have := hq x
    field_simp
  · calc
      _ ≤ ∑ x, B * p x := by
        apply sum_le_sum
        intro x _
        rw [div_le_iff₀ (hq x)]
        nlinarith [mul_le_mul_of_nonneg_left (hb x) (hp x)]
      _ = B := by rw [← mul_sum, hp1, mul_one]

/-- The pushforward of a finite weight by an arbitrary channel. -/
def out (q : X → ℝ) (C : X → I → ℝ) (i : I) := ∑ x, q x * C x i

/-- Dual form of order-two data processing. No positivity is needed on
the trial score s. The output alphabet is arbitrary. -/
theorem dual (q r : X → ℝ) (C : X → I → ℝ) (s : I → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hC : ∀ x i, 0 ≤ C x i) (h1 : ∀ x, ∑ i, C x i = 1) :
    ∑ i, (2 * out (fun x => q x * r x) C i * s i - out q C i * s i ^ 2) ≤
      sqMoment q r := by
  calc
    _ = ∑ i, ∑ x, (2 * (q x * r x * C x i) * s i - q x * C x i * s i ^ 2) := by
      simp only [out, mul_sum, sum_mul, sum_sub_distrib]
    _ ≤ ∑ i, ∑ x, q x * r x ^ 2 * C x i := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro x _
      nlinarith [mul_nonneg (mul_nonneg (hq x) (hC x i)) (sq_nonneg (r x - s i))]
    _ = sqMoment q r := by
      rw [sum_comm]
      simp only [← mul_sum, h1, mul_one, sqMoment]

/-- In particular, if s is the induced density, its squared moment contracts. -/
theorem data_processing (q r : X → ℝ) (C : X → I → ℝ) (s : I → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hC : ∀ x i, 0 ≤ C x i) (h1 : ∀ x, ∑ i, C x i = 1)
    (hs : ∀ i, out (fun x => q x * r x) C i = out q C i * s i) :
    sqMoment (out q C) s ≤ sqMoment q r := by
  refine le_trans (le_of_eq ?_) (dual q r C s hq hC h1)
  apply sum_congr rfl
  intro i _
  rw [hs i]
  ring

/-- If the pushed-forward masses are p M and p u, a pointwise lower
bound on M and upper bound on u suffice. Crucially p may vanish. -/
theorem approximate (q r : X → ℝ) (C : X → I → ℝ) (p s M u : I → ℝ)
    {B ε η : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ η)
    (hq : ∀ x, 0 ≤ q x) (hC : ∀ x i, 0 ≤ C x i) (h1 : ∀ x, ∑ i, C x i = 1)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hs : ∀ i, 0 ≤ s i) (hB : ∀ i, s i ≤ B)
    (hM : ∀ i, out (fun x => q x * r x) C i = p i * M i)
    (hu : ∀ i, out q C i = p i * u i)
    (hε : ∀ i, s i - ε ≤ M i) (hη : ∀ i, u i ≤ 1 + η) :
    sqMoment p s ≤ sqMoment q r + (2 * B * ε + B ^ 2 * η) := by
  let δ := 2 * B * ε + B ^ 2 * η
  have hh (i : I) : s i ^ 2 - δ ≤ 2 * M i * s i - u i * s i ^ 2 := by
    have hsq := pow_le_pow_left₀ (hs i) (hB i) 2
    unfold δ
    linarith only [mul_le_mul_of_nonneg_right (hε i) (hs i),
      mul_le_mul_of_nonneg_right (hη i) (sq_nonneg (s i)),
      mul_le_mul_of_nonneg_right hsq hd,
      mul_le_mul_of_nonneg_right (hB i) he]
  apply sub_le_iff_le_add.mp
  calc
    _ = ∑ i, p i * (s i ^ 2 - δ) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, sqMoment, δ]
    _ ≤ _ := by
      refine le_trans ?_ (dual q r C s hq hC h1)
      apply sum_le_sum
      intro i _
      rw [hM i, hu i]
      exact (mul_le_mul_of_nonneg_left (hh i) (hp i)).trans_eq (by ring)

/-- Taking a logarithm costs no extra factor when the receiving moment
is at least one, as it is for a normalized likelihood ratio. -/
theorem log_cost {a b e : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (he : 0 ≤ e)
    (hab : a ≤ b + e) : Real.log a ≤ Real.log b + e := by
  have h : 0 < b := zero_lt_one.trans_le hb
  have h' := Real.log_le_sub_one_of_pos (div_pos ha h)
  rw [Real.log_div ha.ne' h.ne'] at h'
  have hu : a / b ≤ 1 + e := by
    rw [div_le_iff₀ h]
    nlinarith
  linarith

/-- Two independent finite kernels act as a single kernel on pairs. -/
def tensor (f : X → I → ℝ) (g : Y → J → ℝ) (z : X × Y) (a : I × J) : ℝ :=
  f z.1 a.1 * g z.2 a.2

/-- Unnormalized product weight. -/
def prod (p : X → ℝ) (q : Y → ℝ) (z : X × Y) : ℝ := p z.1 * q z.2

theorem prod_sum (p : X → ℝ) (q : Y → ℝ) :
    ∑ z, prod p q z = (∑ x, p x) * ∑ y, q y := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [prod, mul_sum]

omit [Fintype X] [Fintype Y] in
theorem tensor_sum (f : X → I → ℝ) (g : Y → J → ℝ)
    (hf : ∀ x, ∑ i, f x i = 1) (hg : ∀ y, ∑ j, g y j = 1) (z : X × Y) :
    ∑ a, tensor f g z a = 1 := by
  change ∑ a, prod (f z.1) (g z.2) a = 1
  rw [prod_sum, hf, hg, one_mul]

omit [Fintype I] [Fintype J] in
theorem tensor_out (p : X → ℝ) (q : Y → ℝ) (f : X → I → ℝ) (g : Y → J → ℝ)
    (a : I × J) :
    out (prod p q) (tensor f g) a = out p f a.1 * out q g a.2 := by
  unfold out
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [prod, tensor]
  ring

/-- Conditional output probabilities p_i f_i(x). The test functions
are normalized using the source marginal, not the receiving marginal. -/
def label (p : I → ℝ) (f : X → I → ℝ) (x : X) (i : I) := p i * f x i

omit [Fintype I] in
theorem label_marginal (μ : X → ℝ) (p : I → ℝ) (f : X → I → ℝ) (i : I) :
    out μ (label p f) i = p i * out μ f i := by
  unfold out
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold label
  ring

omit [Fintype I] [Fintype J] in
theorem joint_labels (w : X × Y → ℝ) (p : I → ℝ) (q : J → ℝ) (f : X → I → ℝ)
    (g : Y → J → ℝ) (a : I × J) :
    out w (tensor (label p f) (label q g)) a =
      prod p q a * out w (tensor f g) a := by
  unfold out
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  unfold tensor label prod
  ring

omit [Fintype I] [Fintype J] in
theorem product_labels (μ : X → ℝ) (ν : Y → ℝ) (p : I → ℝ) (q : J → ℝ)
    (f : X → I → ℝ) (g : Y → J → ℝ) (a : I × J) :
    out (prod μ ν) (tensor (label p f) (label q g)) a =
      prod p q a * prod (out μ f) (out ν g) a := by
  rw [tensor_out, label_marginal, label_marginal]
  unfold prod
  ring

/-- Source labels have product reference p ⊗ q and likelihood s. The receiving
spin law has reference μ ⊗ ν and likelihood r. Independent randomized
labeling at the two ends compares the log moments, uniformly in both
alphabet sizes. The bounds on M, u and v are the observation inputs. -/
theorem posterior_comparison
    (μ : X → ℝ) (ν : Y → ℝ) (r : X × Y → ℝ)
    (p : I → ℝ) (q : J → ℝ) (s : I × J → ℝ)
    (f : X → I → ℝ) (g : Y → J → ℝ)
    {B ε δ : ℝ} (hB0 : 0 ≤ B) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hμ1 : ∑ x, μ x = 1) (hν1 : ∑ y, ν y = 1)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hr1 : ∑ z, prod μ ν z * r z = 1) (hs1 : ∑ a, prod p q a * s a = 1)
    (hf : ∀ x i, 0 ≤ f x i) (hg : ∀ y j, 0 ≤ g y j)
    (hf1 : ∀ x, ∑ i, p i * f x i = 1) (hg1 : ∀ y, ∑ j, q j * g y j = 1)
    (hs : ∀ a, 0 ≤ s a) (hB : ∀ a, s a ≤ B)
    (hM : ∀ a, s a - ε ≤ out (fun z => prod μ ν z * r z) (tensor f g) a)
    (hu : ∀ i, out μ f i ≤ 1 + δ) (hv : ∀ j, out ν g j ≤ 1 + δ) :
    Real.log (sqMoment (prod p q) s) ≤ Real.log (sqMoment (prod μ ν) r) +
      (2 * B * ε + B ^ 2 * (2 * δ + δ ^ 2)) := by
  have href : ∀ z, 0 ≤ prod μ ν z := fun z => mul_nonneg (hμ z.1) (hν z.2)
  have htgt : ∀ a, 0 ≤ prod p q a := fun a => mul_nonneg (hp a.1) (hq a.2)
  have hv1 : ∑ z, prod μ ν z = 1 := by rw [prod_sum, hμ1, hν1, one_mul]
  have hw1 : ∑ a, prod p q a = 1 := by rw [prod_sum, hp1, hq1, one_mul]
  refine log_cost (zero_lt_one.trans_le (sqMoment_ge_one _ _ htgt hw1 hs1))
    (sqMoment_ge_one _ _ href hv1 hr1) (by positivity) ?_
  have hC : ∀ z a, 0 ≤ tensor (label p f) (label q g) z a := fun z a =>
    mul_nonneg (mul_nonneg (hp a.1) (hf z.1 a.1)) (mul_nonneg (hq a.2) (hg z.2 a.2))
  refine approximate (prod μ ν) r (tensor (label p f) (label q g)) (prod p q) s
    (out (fun z => prod μ ν z * r z) (tensor f g)) (prod (out μ f) (out ν g))
    he (by positivity) href hC (tensor_sum _ _ hf1 hg1) htgt hw1 hs hB
    (joint_labels _ _ _ _ _) (product_labels _ _ _ _ _ _) hM ?_
  intro a
  have h0 : 0 ≤ out ν g a.2 :=
    sum_nonneg fun y _ => mul_nonneg (hν y) (hg y a.2)
  exact (mul_le_mul (hu a.1) (hv a.2) h0 (by positivity)).trans_eq (by ring)
end Casimir.Data
