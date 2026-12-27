import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Screening on a collar, conditional on the observations

The identities are for finite conditional laws at a fixed realization of the
observation. Association, monotonicity of the Ising predictions, the relative
screening estimate on each cube, and the martingale identities are inputs.
Averaging earlier reveals avoids imposing a posterior bound under arbitrary
additional pins. The final estimate sums individual patch errors.
-/
noncomputable section
namespace Casimir.Screen
open Finset

variable {Ω : Type*} [Fintype Ω]

def avg (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

def pair (p f g : Ω → ℝ) : ℝ := avg p (fun x => f x * g x)

/-- A finite form of the posterior association hypothesis on earlier pins. -/
def Associated [Preorder Ω] (p : Ω → ℝ) : Prop :=
  ∀ f g : Ω → ℝ, Monotone f → Monotone g → avg p f * avg p g ≤ pair p f g

/-- Under a patch event with weight a and conditional response f, dividing
the posterior relative covariance estimate by the probability of the event
compares its response to the unconditioned posterior mean M. -/
theorem remove_weight {u m e b : ℝ} (ha : 0 < u) {v : ℝ}
    (h : |v - u * m| ≤ e * u * b) :
    |v / u - m| ≤ e * b := by
  rw [div_sub' ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha]
  simpa only [mul_right_comm e b u] using h

/-- Earlier exact pins have law p. The functions a and b are the conditional
probabilities of patch + and patch − given the earlier pins. The two
responses f and g are the means of an increasing exterior observable given
the earlier pins and the corresponding patch event. -/
theorem averaged_range [Preorder Ω] {p a b f g : Ω → ℝ} (h : Associated p)
    (ha : Monotone a) (hb : Antitone b)
    (hf : Monotone f) (hg : Monotone g)
    (hpa : 0 < avg p a) (hpb : 0 < avg p b) :
    avg p (fun x => f x - g x) ≤ pair p f a / avg p a - pair p g b / avg p b := by
  have ha' := (le_div_iff₀ hpa).mpr (h f a hf ha)
  have hg' := h g (fun x => -b x) hg hb.neg
  have hneg : avg p (fun x => -b x) = -avg p b := by
    simp [avg]
  have hneg' : pair p g (fun x => -b x) = -pair p g b := by
    simp [pair, avg]
  rw [hneg, hneg', mul_neg, neg_le_neg_iff] at hg'
  have hb' := (div_le_iff₀ hpb).mpr hg'
  have hsub : avg p (fun x => f x - g x) = avg p f - avg p g := by
    simp [avg, mul_sub, sum_sub_distrib]
  rw [hsub]
  exact sub_le_sub ha' hb'

/-- The measured covariance bound is needed only before the earlier exact
pins. Its cost is proportional to the exterior test bound B. -/
theorem screened_range [Preorder Ω] {p a b f g : Ω → ℝ} {M e B : ℝ}
    (h : Associated p) (ha : Monotone a) (hb : Antitone b)
    (hf : Monotone f) (hg : Monotone g)
    (hpa : 0 < avg p a) (hpb : 0 < avg p b)
    (hp : |pair p f a - avg p a * M| ≤ e * avg p a * B)
    (hm : |pair p g b - avg p b * M| ≤ e * avg p b * B) :
    avg p (fun x => f x - g x) ≤ 2 * e * B := by
  apply (averaged_range h ha hb hf hg hpa hpb).trans
  linarith [(abs_le.mp (remove_weight hpa hp)).2, (abs_le.mp (remove_weight hpb hm)).1]

/-- Difference of successive product means from the martingale identities. -/
theorem step_identity (p f g f' g' : Ω → ℝ)
    (hf : pair p f' g = pair p f g) (hg : pair p f g' = pair p f g) :
    pair p f' g' - pair p f g =
      pair p (fun x => f' x - f x) (fun x => g' x - g x) := by
  have hex : pair p (fun x => f' x - f x) (fun x => g' x - g x) =
      pair p f' g' - pair p f' g - pair p f g' + pair p f g := by
    simp only [pair, avg, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [hex, hf, hg]
  ring

/-- Range control for the first martingale and a uniform bound for the
second suffice for a one-step product estimate. -/
theorem one_patch {p f g f' g' R : Ω → ℝ} {B C e : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hc : 0 ≤ C)
    (hf : pair p f' g = pair p f g) (hg : pair p f g' = pair p f g)
    (hR : ∀ x, |f' x - f x| ≤ R x)
    (hC : ∀ x, |g' x - g x| ≤ 2 * C) (hav : avg p R ≤ 2 * e * B) :
    |pair p f' g' - pair p f g| ≤ 4 * B * C * e := by
  rw [step_identity p f g f' g' hf hg]
  calc
    _ ≤ ∑ x, |p x * ((f' x - f x) * (g' x - g x))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, p x * R x * (2 * C) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, abs_mul, abs_of_nonneg (hp x), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hR x) (hC x) (abs_nonneg _)
        ((abs_nonneg _).trans (hR x))) (hp x)
    _ = avg p R * (2 * C) := by rw [avg, sum_mul]
    _ ≤ 2 * e * B * (2 * C) := mul_le_mul_of_nonneg_right hav (by positivity)
    _ = _ := by ring

/-- The initial means are the two posterior means, and the final product
mean is the posterior joint moment by separation of the full reveal. -/
theorem collar {p : Ω → ℝ} (m : ℕ) {B C M N J : ℝ}
    (f g : ℕ → Ω → ℝ) (e : ℕ → ℝ) (R : ℕ → Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hc : 0 ≤ C)
    (h0 : pair p (f 0) (g 0) = M * N) (hm : pair p (f m) (g m) = J)
    (hf : ∀ i < m, pair p (f (i+1)) (g i) = pair p (f i) (g i))
    (hg : ∀ i < m, pair p (f i) (g (i+1)) = pair p (f i) (g i))
    (hR : ∀ i < m, ∀ x, |f (i+1) x - f i x| ≤ R i x)
    (hC : ∀ i < m, ∀ x, |g (i+1) x - g i x| ≤ 2 * C)
    (hav : ∀ i < m, avg p (R i) ≤ 2 * e i * B) :
    |J - M * N| ≤ 4 * B * C * ∑ i ∈ range m, e i := by
  let a := fun i => pair p (f i) (g i)
  have ht : ∑ i ∈ range m, (a (i+1) - a i) = J - M * N := by
    rw [sum_range_sub, show a m = J from hm, show a 0 = M * N from h0]
  rw [← ht, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  exact one_patch hp hc (hf i hi') (hg i hi') (hR i hi') (hC i hi') (hav i hi')

/-- If the relative increment of u is at most that of v, u is bounded
above by B, and v below by 1/B, the absolute upward increment of u is
at most B² times that of v. -/
theorem ratio_increment {u u' v v' B : ℝ} (hb : 0 ≤ B)
    (hu : u ≤ B) (hv : 1 ≤ B * v) (hv' : v ≤ v') (hr : u' * v ≤ u * v') :
    u' - u ≤ B ^ 2 * (v' - v) := by
  by_cases hx : u' ≤ u
  · exact (sub_nonpos.mpr hx).trans (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv'))
  have h1 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (le_of_not_ge hx))
  have h2 : (u' - u) * v ≤ u * (v' - v) := by linarith
  calc
    _ ≤ (u' - u) * (B * v) := by simpa using h1
    _ = B * ((u' - u) * v) := by ring
    _ ≤ B * (u * (v' - v)) := mul_le_mul_of_nonneg_left h2 hb
    _ ≤ B * (B * (v' - v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hv')) hb
    _ = _ := by ring

omit [Fintype Ω] in
/-- Decompose the normalized probability f of any assignment as the
difference of bounded increasing functions. The extreme conditional
likelihood ratios g and h control cross-products even for nonmonotone f.
This algebraic version does not use logarithms. -/
theorem increasing_decomposition [Preorder Ω] {B : ℝ} (hb : 0 ≤ B)
    (f g h : Ω → ℝ) (hf : ∀ i, |f i| ≤ B)
    (hg : ∀ i, 1 ≤ B * g i ∧ |g i| ≤ B) (hh : ∀ i, 1 ≤ B * h i ∧ |h i| ≤ B)
    (mg : Monotone g) (mh : Antitone h)
    (hg' : ∀ i j, i ≤ j → f j * g i ≤ f i * g j)
    (hh' : ∀ i j, i ≤ j → f i * h j ≤ f j * h i) :
    ∃ u v : Ω → ℝ, Monotone u ∧ Monotone v ∧
      (∀ i, |u i| ≤ 2*B^3+B) ∧ (∀ i, |v i| ≤ 2*B^3+B) ∧
      (∀ i, u i - v i = f i) := by
  let v : Ω → ℝ := fun i => B ^ 2 * (g i - h i)
  have hv : ∀ i, |v i| ≤ 2 * B ^ 3 := by
    intro i
    dsimp [v]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ B ^ 2 * (B+B) := mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hg i).2 (hh i).2)) (sq_nonneg _)
      _ = _ := by ring
  -- Use the two extreme ratios symmetrically, splitting f in half.
  refine ⟨fun i => (v i + f i)/2, fun i => (v i - f i)/2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have lower := ratio_increment hb (abs_le.mp (hf j)).2 (hh j).1 (mh hij) (hh' i j hij)
    have upper := mul_nonneg (sq_nonneg B) (sub_nonneg.mpr (mg hij))
    dsimp [v]
    linarith
  · intro i j hij
    have upper := ratio_increment hb (abs_le.mp (hf i)).2 (hg i).1 (mg hij) (hg' i j hij)
    have lower := mul_nonneg (sq_nonneg B) (sub_nonneg.mpr (mh hij))
    dsimp [v]
    linarith
  · intro i
    have h₀ := (abs_add_le (v i) (f i)).trans (add_le_add (hv i) (hf i))
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (v i + f i)]
  · intro i
    have h₀ := (abs_sub (v i) (f i)).trans (add_le_add (hv i) (hf i))
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (v i - f i)]
  · intro i
    ring

/-- A patch bound with prior law on earlier pins and arbitrary posterior
law p on the remainder of the system, linked by a single range identity.
No uniform estimate under the earlier pins themselves is assumed. -/
theorem patch_from_relative {Ξ : Type*} [Fintype Ξ] [Preorder Ξ]
    {p f g f' g' R : Ω → ℝ} {B C e : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hc : 0 ≤ C)
    (hf : pair p f' g = pair p f g) (hg : pair p f g' = pair p f g)
    (hR : ∀ x, |f' x - f x| ≤ R x)
    (hC : ∀ x, |g' x - g x| ≤ 2 * C)
    {q a b u v : Ξ → ℝ} {M : ℝ}
    (h : Associated q) (ha : Monotone a) (hb : Antitone b)
    (hu : Monotone u) (hv : Monotone v)
    (hpa : 0 < avg q a) (hpb : 0 < avg q b)
    (hPlus : |pair q u a - avg q a * M| ≤ e * avg q a * B)
    (hMinus : |pair q v b - avg q b * M| ≤ e * avg q b * B)
    (hlaw : avg p R = avg q (fun x => u x - v x)) :
    |pair p f' g' - pair p f g| ≤ 4 * B * C * e := by
  apply one_patch hp hc hf hg hR hC
  rw [hlaw]
  exact screened_range h ha hb hu hv hpa hpb hPlus hMinus

section Observations

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Uniform test-function estimate for any two observation densities. The
three scalar moments on the hypotheses can be computed as exponential
overlaps of independent signals in the white-noise model. -/
theorem overlap_test {f g h : X → ℝ} {a B t : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hh : ∀ x, |h x| ≤ B)
    (hff : Integrable (fun x => f x * f x) μ)
    (hgg : Integrable (fun x => g x * g x) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hhf : Integrable (fun x => h x * f x) μ)
    (hhg : Integrable (fun x => h x * g x) μ)
    (hf : (∫ x, f x * f x ∂μ) ≤ a + t^2/4)
    (hg : (∫ x, g x * g x ∂μ) ≤ a + t^2/4)
    (hfg' : a - t^2/4 ≤ (∫ x, f x * g x ∂μ)) :
    |(∫ x, h x * f x ∂μ) - (∫ x, h x * g x ∂μ)| ≤ B * t := by
  let D := fun x => f x * f x + g x * g x - 2 * (f x * g x)
  have hD : Integrable D μ := (hff.add hgg).sub (hfg.const_mul 2)
  have hD' : (∫ x, D x ∂μ) ≤ t^2 := by
    dsimp [D]
    rw [integral_sub (show Integrable (fun x => f x * f x + g x * g x) μ from hff.add hgg)
      (hfg.const_mul 2), integral_add hff hgg,
      integral_const_mul]
    linarith
  have hb (x : X) :
      2 * t * |h x * f x - h x * g x| ≤ B * (D x + t^2) := by
    rw [← mul_sub, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right (hh x) (abs_nonneg (f x - g x))
    have h2 : 2 * t * |f x - g x| ≤ D x + t^2 := by
      have hh' := sq_nonneg (|f x - g x| - t)
      dsimp [D]
      nlinarith only [hh', sq_abs (f x - g x)]
    calc
      _ ≤ 2 * t * (B * |f x - g x|) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * (2 * t * |f x - g x|) := by ring
      _ ≤ B * (D x + t^2) := mul_le_mul_of_nonneg_left h2 hB
  have hv := integral_mono ((hhf.sub hhg).abs.const_mul (2*t))
    ((hD.add (integrable_const (t^2))).const_mul B) hb
  simp only [Pi.sub_apply, Pi.add_apply] at hv
  rw [integral_const_mul, integral_const_mul, integral_add hD (integrable_const (t^2)),
      integral_const, probReal_univ, one_smul] at hv
  rw [← integral_sub hhf hhg]
  apply abs_integral_le_integral_abs.trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  exact hv.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hD' (t^2)) hB).trans_eq
    (by ring))

end Observations

/-- A deterministic dose choice for a decreasing axial correlation G.
The volume factor between successive integer scales is at most eight.
The ratio of the two integer scales tends to zero as the overall
observation strength grows. -/
theorem first_crossing {G : ℕ → ℝ} (hg : Antitone G) (hG : ∀ i, 0 ≤ G i)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) (h1 : G 1 * s < 1)
    (ht : 1 ≤ (n : ℝ)^3 * G n * s) :
    ∃ ℓ : ℕ, 1 < ℓ ∧ ℓ ≤ n ∧ 1 ≤ (ℓ : ℝ)^3 * G ℓ * s ∧
      (ℓ : ℝ)^3 * G ℓ * s ≤ 8 ∧
      ((ℓ : ℝ) / n)^3 * ((n : ℝ)^3 * G n * s) ≤ 8 ∧
      ∀ j < ℓ, (j : ℝ)^3 * G j * s < 1 := by
  classical
  have hex : ∃ ℓ : ℕ, 1 ≤ (ℓ : ℝ)^3 * G ℓ * s := ⟨n, ht⟩
  let ℓ := Nat.find hex
  have le : ℓ ≤ n := Nat.find_min' hex ht
  have hl : 1 ≤ (ℓ : ℝ)^3 * G ℓ * s := Nat.find_spec hex
  have hmin (j) (hj : j < ℓ) : (j : ℝ)^3 * G j * s < 1 :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hl1 : 1 < ℓ := by
    by_contra! h
    rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with hz | hz
    · norm_num [hz] at hl
    · simp [hz] at hl
      exact h1.not_ge hl
  have hu : (ℓ : ℝ)^3 * G ℓ * s ≤ 8 := by
    have hl2 : (ℓ : ℝ) ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show ℓ ≤ 2 * (ℓ - 1) by omega)
    have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hl2 3)
      (hg (Nat.sub_le ℓ 1)) (hG _) (by positivity)
    apply (mul_le_mul_of_nonneg_right hm hs).trans
    have hlt := hmin (ℓ-1) (by omega)
    linarith
  refine ⟨ℓ, hl1, le, hl, hu, ?_, hmin⟩
  have he : ((ℓ : ℝ) / n)^3 * ((n : ℝ)^3 * G n * s) = (ℓ : ℝ)^3 * G n * s := by
    rw [div_pow, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (show (n : ℝ)^3 ≠ 0 by positivity)]
  rw [he]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg le) (by positivity : 0 ≤ (ℓ : ℝ)^3)) hs).trans hu


section Hilbert

variable {Ξ I : Type*} [Fintype Ξ] [Fintype I]

/-- Covariance matrix in an orthonormal basis for a centered finite signal.
It is enough to use a basis of the span of both projected signal supports. -/
def kernel (p : Ω → ℝ) (A : Ω → I → ℝ) (i j : I) : ℝ :=
  ∑ x, p x * (A x i * A x j)

/-- Independent draws from p and q. -/
def squaredOverlap (p : Ω → ℝ) (q : Ξ → ℝ)
    (A : Ω → I → ℝ) (B : Ξ → I → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * q y * (∑ i, A x i * B y i)^2

/-- The expected squared overlap is the matrix inner product of the
covariance kernels. No centering is needed for the algebraic identity. -/
theorem square_identity (p : Ω → ℝ) (q : Ξ → ℝ)
    (A : Ω → I → ℝ) (B : Ξ → I → ℝ) :
    squaredOverlap p q A B =
    ∑ i, ∑ j, kernel p A i j * kernel q B i j := by
  let c := fun x y i j => p x * (A x i * A x j) * (q y * (B y i * B y j))
  calc
    _ = ∑ x, ∑ y, ∑ i, ∑ j, c x y i j := by
      unfold squaredOverlap
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [sq, sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [c]
      ring
    _ = ∑ x, ∑ i, ∑ j, ∑ y, c x y i j := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ i, ∑ j, ∑ x, ∑ y, c x y i j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by simp only [kernel, sum_mul_sum, c]

/-- If the two projected kernels have squared Hilbert-Schmidt norm at most
ε, then the projection error in the overlap has second moment at most ε. -/
theorem projected_error {p : Ω → ℝ} {q : Ξ → ℝ}
    {A : Ω → I → ℝ} {B : Ξ → I → ℝ} {ε : ℝ}
    (hA : ∑ i, ∑ j, (kernel p A i j)^2 ≤ ε)
    (hB : ∑ i, ∑ j, (kernel q B i j)^2 ≤ ε) :
    squaredOverlap p q A B ≤ ε := by
  rw [square_identity]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ (show (∑ i, ∑ j, (kernel p A i j)^2) +
      (∑ i, ∑ j, (kernel q B i j)^2) ≤ 2 * ε by linarith)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (kernel p A i j - kernel q B i j)]

end Hilbert


section Likelihood

open MeasureTheory
variable {Ξ X : Type*} [Fintype Ξ] [MeasurableSpace X] {μ : Measure X}

/-- Gaussian shifts with noise readings U and V, variances a and b, and
covariance c. Only the joint moment generating identity is required here. -/
theorem shift_overlap {U V : X → ℝ} {a b c : ℝ}
    (h : (∫ x, Real.exp (U x + V x) ∂μ) = Real.exp ((a + 2*c + b)/2)) :
    (∫ x, Real.exp (U x - a/2) * Real.exp (V x - b/2) ∂μ) = Real.exp c := by
  have he (x : X) : Real.exp (U x - a/2) * Real.exp (V x - b/2) =
      Real.exp (-(a+b)/2) * Real.exp (U x + V x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1
  ring

/-- Transferring the Gaussian shift identity to two mixtures of finite
spin configurations. The two alphabets can have different sizes. -/
theorem mixture_overlap (p : Ω → ℝ) (q : Ξ → ℝ)
    (F : Ω → X → ℝ) (G : Ξ → X → ℝ) (c : Ω → Ξ → ℝ)
    (hint : ∀ i j, Integrable (fun x => F i x * G j x) μ)
    (hid : ∀ i j, (∫ x, F i x * G j x ∂μ) = Real.exp (c i j)) :
    (∫ x, (∑ i, p i * F i x) * (∑ j, q j * G j x) ∂μ) =
      ∑ i, ∑ j, p i * q j * Real.exp (c i j) := by
  let L := fun i j x => p i * q j * (F i x * G j x)
  have hl (i j) : Integrable (L i j) μ := (hint i j).const_mul _
  have hs (i : Ω) : Integrable (fun x => ∑ j, L i j x) μ :=
    integrable_finset_sum univ (fun j _ => hl i j)
  have he (x : X) : (∑ i, p i * F i x) * (∑ j, q j * G j x) =
      ∑ i, ∑ j, L i j x := by
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [L]
    ring
  simp_rw [he]
  rw [integral_finset_sum univ (fun i _ => hs i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum univ (fun j _ => hl i j)]
  apply sum_congr rfl
  intro j _
  dsimp [L]
  rw [integral_const_mul, hid]

end Likelihood


end Casimir.Screen
