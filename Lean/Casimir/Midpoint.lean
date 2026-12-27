import Casimir.Limit
import Casimir.PinOdds

/-!
# Midpoint comparison

The finite inequality concerns two oppositely ordered functions of the
agreement set. The residual and force statements take the corresponding
midpoint bounds as hypotheses.
-/
namespace Casimir.Midpoint
open Filter Topology Finset Casimir.Screen Casimir.Limit

/-- Reweighting by a nonnegative increasing function lowers the mean of a
decreasing test. The cross-product form needs no normalization. -/
theorem agreement_reweight {X : Type*} [DistribLattice X] [OrderBot X] [Fintype X]
    {w f g : X → ℝ} (hw : LatticeWeight w) (hf : Monotone f) (hg : Antitone g)
    (hpos : ∀ x, 0 ≤ f x) :
    (∑ x, w x) * pair w f g ≤ avg w f * avg w g := by
  have h := fkg f (fun x => g ⊥ - g x) w (fun x => (hw.pos x).le)
    hpos (fun x => sub_nonneg.mpr (hg bot_le))
    hf (fun _ _ h => sub_le_sub le_rfl (hg h)) hw.lattice
  change avg w f * avg w (fun x => g ⊥ - g x) ≤
    (∑ x, w x) * pair w f (fun x => g ⊥ - g x) at h
  have h₁ : avg w (fun x => g ⊥ - g x) = (∑ x, w x) * g ⊥ - avg w g := by
    simp only [avg, mul_sub, sum_sub_distrib, sum_mul]
  have h₂ : pair w f (fun x => g ⊥ - g x) = avg w f * g ⊥ - pair w f g := by
    simp only [pair, avg, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  rw [h₁, h₂] at h
  linarith

/-- A one-step difference in the midpoint slack spans two opposite-wall
force increments at twice the separation. -/
theorem force_comparison {plus minus : ℕ → ℝ}
    (h : AntitoneOn (fun k ↦ minus k - plus k - minus (2*k)) {k | 1 ≤ k})
    {d : ℕ} (hd : 1 ≤ d) :
    (minus (2*d) - minus (2*d+1)) + (minus (2*d+1) - minus (2*d+2)) ≤
      (minus d - minus (d+1)) - (plus d - plus (d+1)) := by
  have hs := h hd (hd.trans (Nat.le_succ d)) (Nat.le_succ d)
  dsimp only at hs
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at hs
  linarith

/-- At the doubled separation, the quadratic scaling gives the factor
four. No convergence or convexity of the force increments is needed. -/
theorem amplitude_ratio {plus minus : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hp : Tendsto (scaled plus) atTop (𝓝 a))
    (hm : Tendsto (scaled minus) atTop (𝓝 b))
    (h : ∀ᶠ d in atTop, minus (2*d) ≤ minus d - plus d) :
    4/3 ≤ b/a := by
  have ht : Tendsto (fun d : ℕ ↦ 2*d) atTop atTop :=
    tendsto_atTop_mono (fun d ↦ show d ≤ 2*d by omega) tendsto_id
  have hb : b ≤ 4 * (b - a) := by
    apply le_of_tendsto_of_tendsto (hm.comp ht) ((hm.sub hp).const_mul 4)
    filter_upwards [h] with d hd
    change scaled minus (2*d) ≤ 4 * (scaled minus d - scaled plus d)
    simp only [scaled, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (d : ℝ))]
  rw [le_div_iff₀ ha]
  linarith

end Casimir.Midpoint
