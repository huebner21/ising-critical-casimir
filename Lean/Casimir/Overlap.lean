import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From a common overlap limit to total variation

The densities are all relative to a single probability measure. No
pointwise convergence of the densities or limit random field is needed.
The common two-index limit, including the diagonal, is an input.
-/

noncomputable section
namespace Casimir.Overlap
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def overlap (μ : Measure X) (f g : X → ℝ) : ℝ := ∫ x, f x * g x ∂μ

/-- Total variation distance in the density convention. -/
def tv (μ : Measure X) (f g : X → ℝ) : ℝ := (∫ x, |f x - g x| ∂μ) / 2

theorem square_integral {f g : X → ℝ}
    (hff : Integrable (fun x => f x * f x) μ)
    (hgg : Integrable (fun x => g x * g x) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    Integrable (fun x => (f x - g x)^2) μ ∧
    (∫ x, (f x - g x)^2 ∂μ) = overlap μ f f + overlap μ g g - 2 * overlap μ f g := by
  have he : (fun x => (f x - g x)^2) =
      fun x => f x * f x + g x * g x - 2 * (f x * g x) := by
    funext x
    ring
  rw [he]
  refine ⟨(hff.add hgg).sub (hfg.const_mul 2), ?_⟩
  rw [integral_sub (show Integrable (fun x => f x * f x + g x * g x) μ from hff.add hgg)
    (hfg.const_mul 2), integral_add hff hgg, integral_const_mul]
  rfl

variable [IsProbabilityMeasure μ]

/-- A direct elementary L¹ estimate, uniform in the signal dimension. -/
theorem l1_bound {f g : X → ℝ} {a t : ℝ} (ht : 0 < t)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hff : Integrable (fun x => f x * f x) μ)
    (hgg : Integrable (fun x => g x * g x) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (h1 : overlap μ f f ≤ a + t^2/4) (h2 : overlap μ g g ≤ a + t^2/4)
    (h3 : a - t^2/4 ≤ overlap μ f g) :
    (∫ x, |f x - g x| ∂μ) ≤ t := by
  obtain ⟨hD,hD'⟩ := square_integral hff hgg hfg
  have hpoint (x : X) : 2*t * |f x - g x| ≤ (f x - g x)^2 + t^2 := by
    nlinarith only [sq_nonneg (|f x - g x| - t), sq_abs (f x - g x)]
  have he := integral_mono ((hf.sub hg).abs.const_mul (2*t))
    (hD.add (integrable_const (t^2))) hpoint
  simp only [Pi.sub_apply, Pi.add_apply] at he
  rw [integral_const_mul, integral_add hD (integrable_const (t^2)), hD',
    integral_const, probReal_univ, one_smul] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  linarith

/-- The diagonal and mixed overlaps have a common limit. Applied to
densities of observations, the conclusion is Cauchy in total variation. -/
theorem tv_cauchy (p : ℕ → X → ℝ) (a : ℝ)
    (hp : ∀ n, Integrable (p n) μ)
    (h2 : ∀ n m, Integrable (fun x => p n x * p m x) μ)
    (hlim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      |overlap μ (p n) (p m) - a| < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      tv μ (p n) (p m) < ε := by
  intro ε he
  obtain ⟨N,hN⟩ := hlim (ε^2/4) (by positivity)
  refine ⟨N, ?_⟩
  intro n m hn hm
  have hnn := (abs_lt.mp (hN n n hn hn)).2
  have hmm := (abs_lt.mp (hN m m hm hm)).2
  have hnm := (abs_lt.mp (hN n m hn hm)).1
  have h := l1_bound (a := a) he (hp n) (hp m) (h2 n n) (h2 m m) (h2 n m)
    (by linarith) (by linarith) (by linarith)
  unfold tv
  linarith

end Casimir.Overlap
