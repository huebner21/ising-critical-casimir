import Casimir.ExpGap

/-!
# Mixed terms in the folded four-spin estimate

Expanding the squares isolates the product of the two cross terms.
Joint reflection identifies two pairs of fourth moments, and the two
pairings through the reflection plane cancel in the cumulant difference.
-/

noncomputable section
namespace Casimir.FoldCross
open Casimir.Screen Casimir.ExpGap

variable {Ω : Type*} [Fintype Ω]

private theorem cov_symm (p f g : Ω → ℝ) : cov p f g = cov p g f := by
  simp only [cov, pair, mul_comm (avg p f) (avg p g), mul_comm (f _) (g _)]

private theorem cov_add (p f g k : Ω → ℝ) :
    cov p (f + g) k = cov p f k + cov p g k := by
  simp only [cov, pair, avg, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem cov_sub (p f g k : Ω → ℝ) :
    cov p f (g - k) = cov p f g - cov p f k := by
  simp only [cov, pair, avg, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem square_sum (p f g k : Ω → ℝ) :
    cov p ((f + g) ^ 2) k =
      cov p (f ^ 2) k + cov p (g ^ 2) k + 2 * cov p (f * g) k := by
  rw [show (f + g) ^ 2 = f ^ 2 + g ^ 2 + (f * g + f * g) by ring]
  simp only [cov_add, two_mul]

/-- Drop the two nonpositive diagonal terms in one square. -/
theorem square_sum_le {p U₁ U₂ F : Ω → ℝ}
    (h₁ : cov p (U₁ ^ 2) F ≤ 0) (h₂ : cov p (U₂ ^ 2) F ≤ 0) :
    cov p ((U₁ + U₂) ^ 2) F ≤ 2 * cov p (U₁ * U₂) F := by
  rw [square_sum]
  linarith

/-- Four grouped signs suffice when both variables are sums. -/
theorem square_sums_le {p U₁ U₂ D₁ D₂ : Ω → ℝ}
    (h₁ : cov p (U₁ ^ 2) ((D₁ + D₂) ^ 2) ≤ 0)
    (h₂ : cov p (U₂ ^ 2) ((D₁ + D₂) ^ 2) ≤ 0)
    (k₁ : cov p (U₁ * U₂) (D₁ ^ 2) ≤ 0)
    (k₂ : cov p (U₁ * U₂) (D₂ ^ 2) ≤ 0) :
    cov p ((U₁ + U₂) ^ 2) ((D₁ + D₂) ^ 2) ≤ 4 * cov p (U₁ * U₂) (D₁ * D₂) := by
  have h := square_sum_le h₁ h₂
  rw [cov_symm p (U₁ * U₂), square_sum p D₁ D₂] at h
  simp only [cov_symm p _ (U₁ * U₂)] at h
  linarith only [h, k₁, k₂]

/-- Alternatively assume the signs of the eight other products separately. -/
theorem eight_signs_le {p U₁ U₂ D₁ D₂ : Ω → ℝ}
    (h₁₁ : cov p (U₁ ^ 2) (D₁ ^ 2) ≤ 0) (h₁₂ : cov p (U₁ ^ 2) (D₂ ^ 2) ≤ 0)
    (h₁₃ : cov p (U₁ ^ 2) (D₁ * D₂) ≤ 0)
    (h₂₁ : cov p (U₂ ^ 2) (D₁ ^ 2) ≤ 0) (h₂₂ : cov p (U₂ ^ 2) (D₂ ^ 2) ≤ 0)
    (h₂₃ : cov p (U₂ ^ 2) (D₁ * D₂) ≤ 0)
    (h₃₁ : cov p (U₁ * U₂) (D₁ ^ 2) ≤ 0) (h₃₂ : cov p (U₁ * U₂) (D₂ ^ 2) ≤ 0) :
    cov p ((U₁ + U₂) ^ 2) ((D₁ + D₂) ^ 2) ≤ 4 * cov p (U₁ * U₂) (D₁ * D₂) := by
  refine square_sums_le ?_ ?_ h₃₁ h₃₂
  · rw [cov_symm, square_sum]
    simp only [cov_symm p _ (U₁ ^ 2)]
    linarith only [h₁₁, h₁₂, h₁₃]
  · rw [cov_symm, square_sum]
    simp only [cov_symm p _ (U₂ ^ 2)]
    linarith only [h₂₁, h₂₂, h₂₃]

/-- Minus one half the fourth cumulant for centered observables. -/
def J (p a b y z : Ω → ℝ) : ℝ :=
  (pair p a b * pair p y z + pair p a y * pair p b z + pair p a z * pair p b y -
    pair p (a * b) (y * z)) / 2

/-- Joint reflection preserves both product covariances. The equalities
on the two-point functions kill the remaining cross pairings. -/
theorem reflected_cov {p a b y z yr zr : Ω → ℝ}
    (hs : cov p (a * b) (yr * zr) = cov p (a * b) (y * z))
    (hm : cov p (a * b) (yr * z) = cov p (a * b) (y * zr))
    (ha : pair p a zr = pair p a z) (hb : pair p b zr = pair p b z) :
    cov p (a * b) ((y - yr) * (z - zr)) = -4 * (J p a b y z - J p a b y zr) := by
  rw [sub_mul, mul_sub, mul_sub, cov_sub, cov_sub, cov_sub, hs, hm]
  simp only [J, ha, hb]
  simp only [cov, pair, avg, Pi.mul_apply]
  ring

/-- A measure-preserving involution fixing the two central observables
implies all four moment identities used in `reflected_cov`. -/
theorem reflected_cov_of_involution {p a b y z : Ω → ℝ} (θ : Equiv.Perm Ω)
    (hi : Function.Involutive θ) (hp : ∀ x, p (θ x) = p x)
    (ha : ∀ x, a (θ x) = a x) (hb : ∀ x, b (θ x) = b x) :
    cov p (a * b) ((y - y ∘ θ) * (z - z ∘ θ)) =
      -4 * (J p a b y z - J p a b y (z ∘ θ)) := by
  have av (f g : Ω → ℝ) (h : ∀ x, f x = g (θ x)) : avg p f = avg p g := by
    unfold avg
    exact Fintype.sum_equiv θ _ _ fun x => by rw [hp, h]
  have pa (k f g : Ω → ℝ) (hk : ∀ x, k (θ x) = k x) (h : ∀ x, f x = g (θ x)) :
      pair p k f = pair p k g := by
    apply av
    intro x
    rw [hk, h]
  have cv (f g : Ω → ℝ) (h : ∀ x, f x = g (θ x)) :
      cov p (a * b) f = cov p (a * b) g := by
    unfold cov
    rw [av f g h, pa (a * b) f g (by simp [ha, hb]) h]
  refine reflected_cov (cv _ _ fun _ => rfl) (cv _ _ ?_)
    (pa _ _ _ ha fun _ => rfl) (pa _ _ _ hb fun _ => rfl)
  intro x
  simp only [Pi.mul_apply, Function.comp_apply, hi x]

end Casimir.FoldCross
