import Casimir.UniformGap
import Casimir.Limit

/-!
# Cubic force orders without a mesh comparison

The midpoint inequality supplies the missing lower bound on the residual
difference. All four force orders then follow by discrete secants.
-/
namespace Casimir.CubicOrder
open Filter Casimir.Secants Casimir.Limit

/-- Evaluating the opposite-wall lower bound at twice the separation
costs a factor of four in the scaled residual difference. -/
theorem wall_gap {plus minus : ℕ → ℝ} {c B : ℝ}
    (hp : ∀ᶠ n in atTop, c ≤ scaled plus n)
    (hm : ∀ᶠ n in atTop, scaled minus n ≤ B)
    (ho : ∀ᶠ n in atTop, plus n ≤ minus n)
    (hmid : ∀ᶠ n in atTop, minus (2*n) ≤ minus n - plus n) :
    (∀ᶠ n in atTop, c ≤ scaled minus n ∧ scaled minus n ≤ B) ∧
    (∀ᶠ n : ℕ in atTop, c/4 ≤ (n : ℝ)^2 * (minus n - plus n) ∧
      (n : ℝ)^2 * (minus n - plus n) ≤ B-c) := by
  have hlo : ∀ᶠ n in atTop, c ≤ scaled minus n := by
    filter_upwards [hp, ho] with n hn hle
    exact hn.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  have hd : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2*n by omega) tendsto_id
  refine ⟨hlo.and hm, ?_⟩
  filter_upwards [hp, hm, hd.eventually hlo, hmid] with n hp' hm' h2 hmid'
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hmid' (sq_nonneg _))
    simp only [scaled, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith only [h2]
  · rw [mul_sub]
    exact sub_le_sub hm' hp'

/-- Simultaneous two-sided cubic bounds for the three force magnitudes
and their wall gap, together with a strict relative margin at every
positive thickness. The periodic input is scaled at half the period.
Only the two convexities used for the uniform margin must start at one. -/
theorem film_orders {plus minus period : ℕ → ℝ} {N : ℕ} {c C B t T : ℝ}
    (hc : 0 < c) (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, c ≤ scaled plus n ∧ scaled plus n ≤ C)
    (hm : ∀ᶠ n in atTop, scaled minus n ≤ B)
    (he : ∀ᶠ n in atTop, t ≤ scaled (fun k ↦ period (2*k)) n ∧
      scaled (fun k ↦ period (2*k)) n ≤ T)
    (ho : ∀ᶠ n in atTop, plus n ≤ minus n)
    (hmid : ∀ᶠ n in atTop, minus (2*n) ≤ minus n - plus n)
    (hcp : ConvexFrom plus 1) (hcm : ConvexFrom minus N)
    (hct : ConvexFrom period N) (hmono : AntitoneOn period {i | N ≤ i})
    (hcd : ConvexFrom (fun k ↦ minus k - plus k) 1) :
    ∃ a b p g δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < g ∧ 0 < δ ∧
      (∀ᶠ n in atTop,
        a < drop plus n ∧ drop plus n < 8*C ∧
        b < drop minus n ∧ drop minus n < 8*B ∧
        p < drop period n ∧ drop period n < 8*(16*T) ∧
        g < drop minus n - drop plus n ∧ drop minus n - drop plus n < 8*(B-c)) ∧
      ∀ n ≥ 1, 0 < forward plus n ∧ (1+δ) * forward plus n ≤ forward minus n := by
  obtain ⟨hminus, hgap⟩ := wall_gap (hp.mono fun _ h ↦ h.1) hm ho hmid
  have hq : 0 < c/4 := by positivity
  obtain ⟨a, ha, hA⟩ := force_order hcp hc hp
  obtain ⟨b, hb, hB⟩ := force_order hcm hc hminus
  obtain ⟨p, hpos, hP⟩ := periodic_force_order hct hmono ht he
  obtain ⟨g, hg, hG⟩ := force_order hcd hq hgap
  obtain ⟨δ, hδ, hratio⟩ := uniform_ratio hcp hcd hc hq hp hgap
  refine ⟨a, b, p, g, δ, ha, hb, hpos, hg, hδ, ?_, hratio⟩
  filter_upwards [hA, hB, hP, hG] with n h₁ h₂ h₃ h₄
  refine ⟨h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, ?_⟩
  rw [show drop minus n - drop plus n =
      (n : ℝ)^3 * ((minus n - plus n) - (minus (n+1) - plus (n+1))) by
    unfold drop
    ring]
  exact h₄

end Casimir.CubicOrder
