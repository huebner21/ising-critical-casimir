import Casimir.Strict
import Casimir.Secants

/-!
Sign comparison at arbitrary coupling, without any critical scale estimates.
Log-concavity of the stationary product follows in the paper from the
four-layer comparison. Convergence at fixed width follows from mixing.
The final lemma needs convergence only of the two force increments.
-/
namespace Casimir.Order
open Filter Topology Casimir.Secants

/-- A convex sequence converging to zero can only fall. -/
theorem falling {x : ℕ → ℝ} {N : ℕ} (h : ConvexFrom x N)
    (hz : Tendsto x atTop (𝓝 0)) {d : ℕ} (hd : N ≤ d) :
    0 ≤ x d - x (d+1) := by
  by_contra! hbad
  have hp : 0 < x (d+1) - x d := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨k,hk⟩ := exists_nat_gt ((1 - x d) / (x (d+1) - x d))
  have hs := support h hd (show N ≤ d + m + k by omega)
  have he : x (d+m+k) < 1 := hm _ (by omega)
  push_cast at hs
  nlinarith only [hs,he,(div_lt_iff₀ hp).mp hk,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp.le]

theorem product_falls {c : ℕ → ℝ} {N : ℕ}
    (hpos : ∀ i ≥ N, 0 < c i)
    (h : ∀ i ≥ N, c i * c (i+2) ≤ (c (i+1))^2)
    (hmix : Tendsto c atTop (𝓝 1)) :
    ∀ d ≥ N, 0 ≤ -Real.log (c d) - (-Real.log (c (d+1))) := by
  have hv : ConvexFrom (fun i ↦ -Real.log (c i)) N := by
    intro i hi
    exact Strict.product_convex (hpos i hi) (hpos _ (by omega))
      (hpos _ (by omega)) (h i hi)
  have ht : Tendsto (fun i ↦ -Real.log (c i)) atTop (𝓝 0) := by
    simpa using (hmix.log one_ne_zero).neg
  exact fun _ hd ↦ falling hv ht hd

/-- Abstract stationary-cylinder statement. p and m are signed residuals
at the two signs. The product enters through the exact log identity. -/
theorem compare {p m c : ℕ → ℝ} {N : ℕ}
    (hp : ConvexFrom p N) (hz : Tendsto p atTop (𝓝 0))
    (hpos : ∀ i ≥ N, 0 < c i)
    (h : ∀ i ≥ N, c i * c (i+2) ≤ (c (i+1))^2)
    (hmix : Tendsto c atTop (𝓝 1))
    (hid : ∀ i ≥ N, m i - p i = -Real.log (c i)) {d : ℕ} (hd : N ≤ d) :
    0 ≤ p d - p (d+1) ∧ p d - p (d+1) ≤ m d - m (d+1) := by
  have hu := product_falls hpos h hmix d hd
  rw [← hid _ hd, ← hid _ (show N ≤ d+1 by omega)] at hu
  exact ⟨falling hp hz hd, by linarith⟩

theorem width_limit {p m : ℕ → ℝ} {a b : ℝ} (hp : Tendsto p atTop (𝓝 a))
    (hm : Tendsto m atTop (𝓝 b)) (h : ∀ᶠ i in atTop, 0 ≤ p i ∧ p i ≤ m i) :
    0 ≤ a ∧ a ≤ b :=
  ⟨ge_of_tendsto hp (h.mono fun _ hi ↦ hi.1),
    le_of_tendsto_of_tendsto hp hm (h.mono fun _ hi ↦ hi.2)⟩

end Casimir.Order
