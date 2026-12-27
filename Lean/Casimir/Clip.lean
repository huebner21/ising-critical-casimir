import Casimir.Overlap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
Project the replica overlap before taking a bounded continuous test. The
second exponential moment is needed for the unprojected overlap only.
The distribution on each mesh pair is finite and may depend on both indices.
The precision of the Gaussian observations is absorbed into the overlap.
-/
noncomputable section
namespace Casimir.Clip
open Real Finset MeasureTheory
open Casimir.Overlap

def cut (A x : ℝ) : ℝ := min (exp x) A

private theorem ordered {A : ℝ} (hA : 0 < A) {x y : ℝ} (h : y ≤ x) :
    cut A x - cut A y ≤ A * (x-y) := by
  by_cases hy : A ≤ exp y
  · rw [cut, cut, min_eq_right hy, min_eq_right (hy.trans (exp_le_exp.mpr h)), sub_self]
    exact mul_nonneg hA.le (sub_nonneg.mpr h)
  let z := min x (log A)
  have hz : exp z = cut A x := by
    dsimp [z, cut]
    rcases le_total x (log A) with hx|hx
    · have h' := exp_le_exp.mpr hx
      rw [exp_log hA] at h'
      rw [min_eq_left hx, min_eq_left h']
    · have h' := exp_le_exp.mpr hx
      rw [exp_log hA] at h'
      rw [min_eq_right hx, min_eq_right h', exp_log hA]
  have h1 := add_one_le_exp (y-z)
  rw [exp_sub, le_div_iff₀ (exp_pos z)] at h1
  have h2 : z ≤ x := min_le_left _ _
  have h3 : exp z ≤ A := hz.trans_le (min_le_right _ _)
  have h4 : cut A y = exp y := min_eq_left (le_of_not_ge hy)
  rw [← hz, h4]
  nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (exp_pos z).le,
    mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr h)]

theorem cut_lipschitz {A : ℝ} (hA : 0 < A) (x y : ℝ) :
    |cut A x - cut A y| ≤ A * |x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (show cut A y ≤ cut A x from
      min_le_min (exp_le_exp.mpr h) le_rfl)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered hA h
  · rw [abs_sub_comm, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (show cut A x ≤ cut A y from
        min_le_min (exp_le_exp.mpr h) le_rfl)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered hA h

theorem pointwise {A : ℝ} (hA : 0 < A) (x y : ℝ) :
    |exp x - cut A y| ≤ exp (2*x) / A + A * |x-y| := by
  refine (abs_sub_le (exp x) (cut A x) (cut A y)).trans
    (add_le_add ?_ (cut_lipschitz hA x y))
  rw [abs_of_nonneg (sub_nonneg.mpr (show cut A x ≤ exp x from min_le_left _ _)),
    le_div_iff₀ hA, two_mul, exp_add]
  rcases le_total (exp x) A with h|h
  · rw [cut, min_eq_left h, sub_self, zero_mul]
    exact mul_self_nonneg _
  · rw [cut, min_eq_right h]
    nlinarith only [sq_nonneg A, mul_le_mul_of_nonneg_left h (exp_pos x).le]

/-- A mesh pair, with the original signal overlap and its finite-rank
approximations on the same pair of independent spin samples. -/
structure Samples where
  size : ℕ
  p : Fin size → ℝ
  pos : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  x : Fin size → ℝ
  proj : ℕ → Fin size → ℝ

namespace Samples
variable (s : Samples)

def cost := ∑ i, s.p i * exp (s.x i)
def moment := ∑ i, s.p i * exp (2*s.x i)
def probe (A : ℝ) (r : ℕ) := ∑ i, s.p i * cut A (s.proj r i)
def err (r : ℕ) := ∑ i, s.p i * (s.x i - s.proj r i)^2

theorem l1 {r : ℕ} {u : ℝ} (hu : 0 < u) (he : s.err r ≤ u^2) :
    ∑ i, s.p i * |s.x i - s.proj r i| ≤ u := by
  have b : ∀ x : ℝ, (2*u)*|x| ≤ x^2 + u^2 := by
    intro x
    nlinarith only [sq_nonneg (|x|-u), sq_abs x]
  apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
  calc
    _ ≤ ∑ i, s.p i * ((s.x i - s.proj r i)^2 + u^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (b _) (s.pos i)
    _ = s.err r + u^2 := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, s.norm, one_mul, err]
    _ ≤ _ := by linarith

theorem bound {A u M : ℝ} {r : ℕ} (hA : 0 < A) (hu : 0 < u)
    (hm : s.moment ≤ M) (he : s.err r ≤ u^2) :
    |s.cost - s.probe A r| ≤ M / A + A*u := by
  unfold cost probe
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, s.p i * (exp (2*s.x i) / A + A*|s.x i - s.proj r i|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (s.pos i)]
      exact mul_le_mul_of_nonneg_left (pointwise hA _ _) (s.pos i)
    _ = s.moment / A + A * ∑ i, s.p i * |s.x i - s.proj r i| := by
      simp only [moment, sum_div, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hm hA.le)
      (mul_le_mul_of_nonneg_left (s.l1 hu he) hA.le)
end Samples

/-- The first two inputs follow from exponential integrability and the
Hilbert-Schmidt approximation. The third follows from finite-dimensional
weak convergence by applying a bounded continuous test. -/
structure Approximation (s : ℕ → ℕ → Samples) : Prop where
  tail : ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, (s n m).moment ≤ M
  project : ∀ u : ℝ, 0 < u → ∃ r N : ℕ, ∀ n ≥ N, ∀ m ≥ N, (s n m).err r ≤ u^2
  weak : ∀ A : ℝ, 0 < A → ∀ r : ℕ, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, ∃ N : ℕ,
    ∀ n ≥ N, ∀ m ≥ N, |(s n m).probe A r - a| ≤ δ

theorem common_window {s : ℕ → ℕ → Samples} (h : Approximation s)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ a : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |(s n m).cost - a| ≤ δ := by
  obtain ⟨M,hM,N,hN⟩ := h.tail
  let A := M / (δ/3)
  have hA : 0 < A := by unfold A; positivity
  let u := (δ/3)/A
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨r,P,hP⟩ := h.project u hu
  obtain ⟨a,Q,hQ⟩ := h.weak A hA r (δ/3) (by positivity)
  refine ⟨a, max N (max P Q), ?_⟩
  intro n hn m hm
  have b := (s n m).bound hA hu (hN n (by omega) m (by omega)) (hP n (by omega) m (by omega))
  have b' := hQ n (by omega) m (by omega)
  have he : M/A = δ/3 := by
    apply (div_eq_iff hA.ne').mpr
    exact (mul_div_cancel₀ M (show δ/3 ≠ 0 by positivity)).symm
  have he' : A*u = δ/3 := mul_div_cancel₀ _ hA.ne'
  rw [he, he'] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add b b').trans (by linarith))

/-- The data densities now follow directly from the three approximation
conditions and the Gaussian overlap formula. -/
theorem observation_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {s : ℕ → ℕ → Samples} (h : Approximation s)
    (p : ℕ → X → ℝ) (hp : ∀ n, Integrable (p n) μ)
    (h2 : ∀ n m, Integrable (fun x => p n x * p m x) μ)
    (hid : ∀ n m, overlap μ (p n) (p m) = (s n m).cost) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, tv μ (p n) (p m) < ε := by
  intro ε he
  obtain ⟨a,N,hN⟩ := common_window h (ε^2/4) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn m hm
  have b := l1_bound (a := a) he (hp n) (hp m) (h2 n n) (h2 m m) (h2 n m)
    (by rw [hid]; linarith [(abs_le.mp (hN n hn n hn)).2])
    (by rw [hid]; linarith [(abs_le.mp (hN m hm m hm)).2])
    (by rw [hid]; linarith [(abs_le.mp (hN n hn m hm)).1])
  unfold tv
  linarith
end Casimir.Clip
