import Casimir.FoldCross

/-!
# Local cost for soft fields

The reflected cumulant gap and the signs of mixed power covariances yield a
lower bound on the negative log ratio of exponential moments. No pinning or
packing limit is used here.
-/

noncomputable section
namespace Casimir.SoftCost
open Casimir.Screen Casimir.ExpGap Casimir.FoldCross

variable {Ω : Type*} [Fintype Ω]

/-- Exponential moment of a field under the finite law. -/
def moment (p f : Ω → ℝ) : ℝ := avg p (fun x => Real.exp (f x))

/-- The soft cost of applying the two fields together. -/
def cost (p U D : Ω → ℝ) : ℝ :=
  -Real.log (moment p (U + D) / (moment p U * moment p D))

/-- A positive joint moment and the strict deficit already imply positivity
of the product of means and its upper bound. -/
theorem log_cost {A B c M : ℝ} (hc : 0 < c) (hA : 0 < A) (hM : B ≤ M)
    (hg : A - B ≤ -2 * c) : 2 * c / M ≤ -Real.log (A / B) := by
  have hB : 0 < B := by linarith
  calc
    _ ≤ 2 * c / B := div_le_div_of_nonneg_left (by positivity) hB hM
    _ ≤ 1 - A / B := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hB]
      linarith
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (div_pos hA hB)]

/-- Pass from the mixed fourth moment through the exponential covariance
to a uniform logarithmic cost. -/
theorem cost_of_moments {p U D : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hpow : ∀ i j : ℕ, cov p (U ^ i) (D ^ j) ≤ 0)
    (h₂ : cov p (U ^ 2) (D ^ 2) ≤ -8 * c)
    (hj : 0 < moment p (U + D)) (hM : moment p U * moment p D ≤ M) :
    2 * c / M ≤ cost p U D := by
  apply log_cost hc hj hM
  simpa only [cov, pair, moment, Pi.add_apply, Real.exp_add] using
    (exp_gap (U := U) (D := D) hpow h₂)

/-- Antisymmetric field obtained by reflection. -/
abbrev diff (θ : Equiv.Perm Ω) (y : Ω → ℝ) : Ω → ℝ := y - y ∘ θ

/-- For four patches, retain the cross term of each square. The resulting
fourth-moment deficit is at least `16 * c`, so `8 * c` suffices for the stated
cost. The sign hypotheses and the bound on the means are inputs. -/
theorem soft_cost {p a b y z : Ω → ℝ} {c M : ℝ} (θ : Equiv.Perm Ω)
    (hi : Function.Involutive θ) (hp : ∀ x, p (θ x) = p x)
    (ha : ∀ x, a (θ x) = a x) (hb : ∀ x, b (θ x) = b x)
    (hc : 0 < c) (hJ : c ≤ J p a b y z - J p a b y (z ∘ θ))
    (h₁ : cov p (a ^ 2) ((diff θ y + diff θ z) ^ 2) ≤ 0)
    (h₂ : cov p (b ^ 2) ((diff θ y + diff θ z) ^ 2) ≤ 0)
    (k₁ : cov p (a * b) (diff θ y ^ 2) ≤ 0)
    (k₂ : cov p (a * b) (diff θ z ^ 2) ≤ 0)
    (hpow : ∀ i j : ℕ, cov p ((a + b) ^ i) ((diff θ y + diff θ z) ^ j) ≤ 0)
    (hj : 0 < moment p (a + b + (diff θ y + diff θ z)))
    (hM : moment p (a + b) * moment p (diff θ y + diff θ z) ≤ M) :
    2 * c / M ≤ cost p (a + b) (diff θ y + diff θ z) := by
  refine cost_of_moments hc hpow ?_ hj hM
  have h := square_sums_le h₁ h₂ k₁ k₂
  have hr : cov p (a * b) (diff θ y * diff θ z) =
      -4 * (J p a b y z - J p a b y (z ∘ θ)) :=
    reflected_cov_of_involution θ hi hp ha hb
  linarith only [h, hr, hJ, hc]

end Casimir.SoftCost
