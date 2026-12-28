import Casimir.Slab

/-!
Relative probability errors and the area limit for a packed array.
The packing count, conditional log bounds and monotonicity on enlargement
are inputs. The estimate holds before sending the slab thickness to zero.
-/
namespace Casimir.Packed
open Filter Topology
noncomputable section

/-- Subtracting three log errors retains at least half the local cost. -/
theorem local_gain {a b d a' b' d' η : ℝ} (h : η ≤ a + b - d)
    (ha : a - η/6 ≤ a') (hb : b - η/6 ≤ b') (hd : d' ≤ d + η/6) :
    η/2 ≤ a' + b' - d' := by linarith

/-- Each contribution is the conditional log cost of one group.
In the application v is the enlarged cost divided by the area. -/
theorem density {η κ : ℝ} (he : 0 < η) {n : ℕ} {v : ℕ → ℝ} {D : ℝ}
    (hv : Tendsto v atTop (𝓝 D))
    (pack : ∀ᶠ W : ℕ in atTop, ∃ (k : ℕ) (u : Fin k → ℝ),
      κ * (W : ℝ)^2 ≤ (k : ℝ) * (n : ℝ)^2 ∧
      (∀ i, η/2 ≤ u i) ∧ (∑ i, u i) ≤ (W : ℝ)^2 * v W) :
    κ * η/2 ≤ (n : ℝ)^2 * D := by
  apply ge_of_tendsto (hv.const_mul ((n : ℝ)^2))
  filter_upwards [pack, eventually_ge_atTop 1] with W hw hW
  obtain ⟨k, u, hk, hu, hc⟩ := hw
  have hs : (k : ℝ) * (η/2) ≤ (W : ℝ)^2 * v W := by
    refine le_trans ?_ hc
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  have hw' : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W from hW)
  apply le_of_mul_le_mul_left _ (pow_pos hw' 2)
  calc
    _ = (κ * (W : ℝ)^2) * (η/2) := by ring
    _ ≤ ((k : ℝ) * (n : ℝ)^2) * (η/2) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = (n : ℝ)^2 * ((k : ℝ) * (η/2)) := by ring
    _ ≤ (n : ℝ)^2 * ((W : ℝ)^2 * v W) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by ring

end
end Casimir.Packed
