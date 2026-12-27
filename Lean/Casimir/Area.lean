import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Area limit from a two-sided cut estimate

This argument needs no exact superadditivity, lower cost, or a priori area
bound. The proof intersects the allowable closed intervals directly, without
first extracting subsequences or losing a factor in the error term.
-/

open Filter Topology
namespace Casimir.Area
noncomputable section

def density (F : ℕ → ℝ) (W : ℕ) : ℝ := F W / (W : ℝ)^2

def radius (C : ℝ) (n W : ℕ) : ℝ := (C / n) / (W : ℝ)

/-- The only geometric assumption, with integer tile counts. -/
def Cut (F : ℕ → ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ W : ℕ, 8*n ≤ W → ∀ k : ℕ, 0 < k →
    |F (k*W) - (k : ℝ)^2 * F W| ≤ (k : ℝ)^2 * (C * W / n)

variable {F G : ℕ → ℝ} {C D : ℝ} {n W V k : ℕ}

theorem density_error_iff (hw : 0 < W) {a : ℝ} :
    |density F W - a| ≤ radius C n W ↔ |F W - (W : ℝ)^2 * a| ≤ C * W / n := by
  have he : density F W - a = (F W - (W : ℝ)^2 * a) / (W : ℝ)^2 := by
    unfold density
    field_simp
  have hr : radius C n W * (W : ℝ)^2 = C * W / n := by
    unfold radius
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    ring
  rw [he, abs_div, abs_of_nonneg (sq_nonneg (W : ℝ)), div_le_iff₀ (by positivity), hr]

theorem normalized_cut (hn : 0 < n) (h : Cut F n C)
    (hw : 8*n ≤ W) (hk : 0 < k) :
    |density F (k*W) - density F W| ≤ radius C n W := by
  have hw' : 0 < W := by omega
  have he : density F (k*W) - density F W =
      (F (k*W) - (k : ℝ)^2 * F W) / ((k : ℝ)^2 * (W : ℝ)^2) := by
    unfold density
    rw [Nat.cast_mul]
    field_simp
  have hr : radius C n W * ((k : ℝ)^2 * (W : ℝ)^2) =
      (k : ℝ)^2 * (C * W / n) := by
    unfold radius
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < (k : ℝ)^2 * (W : ℝ)^2),
    div_le_iff₀ (by positivity), hr]
  exact h W hw k hk

/-- Two widths give overlapping intervals because the density at their
product belongs to both. -/
theorem common_multiple (hn : 0 < n) (h : Cut F n C)
    (hw : 8*n ≤ W) (hv : 8*n ≤ V) :
    density F W - radius C n W ≤ density F V + radius C n V := by
  have hl := (abs_le.mp (normalized_cut hn h hw (show 0 < V by omega))).1
  have hr := (abs_le.mp (normalized_cut hn h hv (show 0 < W by omega))).2
  rw [Nat.mul_comm W V] at hr
  linarith

theorem limit_of_error {a : ℝ} (hn : 0 < n)
    (he : ∀ W, 8*n ≤ W → |F W - (W : ℝ)^2 * a| ≤ C * W / n) :
    Tendsto (density F) atTop (𝓝 a) := by
  have hzero : Tendsto (radius C n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbounds : ∀ᶠ W in atTop, |density F W - a| ≤ radius C n W := by
    filter_upwards [eventually_ge_atTop (8*n)] with W hw
    exact (density_error_iff (by omega)).mpr (he W hw)
  have hlo : Tendsto (fun W ↦ a - radius C n W) atTop (𝓝 a) := by
    simpa only [sub_zero] using hzero.const_sub a
  have hhi : Tendsto (fun W ↦ a + radius C n W) atTop (𝓝 a) := by
    simpa only [add_zero] using hzero.const_add a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbounds] with W hw
    linarith [(abs_le.mp hw).1]
  · filter_upwards [hbounds] with W hw
    linarith [(abs_le.mp hw).2]

theorem area_limit (hn : 0 < n) (h : Cut F n C) :
    ∃ a : ℝ, Tendsto (density F) atTop (𝓝 a) ∧
      ∀ W, 8*n ≤ W → |F W - (W : ℝ)^2 * a| ≤ C * W / n := by
  let S := {x : ℝ | ∃ W : ℕ, 8*n ≤ W ∧ x = density F W - radius C n W}
  have hne : S.Nonempty := ⟨_, 8*n, le_rfl, rfl⟩
  have hu (V : ℕ) (hv : 8*n ≤ V) : ∀ x ∈ S, x ≤ density F V + radius C n V := by
    rintro x ⟨W, hw, rfl⟩
    exact common_multiple hn h hw hv
  have hb : BddAbove S := ⟨_, fun _ hx ↦ hu (8*n) le_rfl _ hx⟩
  have he (W : ℕ) (hw : 8*n ≤ W) :
      |F W - (W : ℝ)^2 * sSup S| ≤ C * W / n := by
    have hl : density F W - radius C n W ≤ sSup S :=
      le_csSup hb ⟨W, hw, rfl⟩
    have hh := csSup_le hne (hu W hw)
    apply (density_error_iff (by omega)).mp
    rw [abs_le]
    constructor <;> linarith
  exact ⟨sSup S, limit_of_error hn he, he⟩

/-- A second family differing by a perimeter cost has the same limit,
and the two finite-width constants add. -/
theorem change_sides (hn : 0 < n) {a : ℝ}
    (h : ∀ W, 8*n ≤ W → |F W - (W : ℝ)^2 * a| ≤ C * W / n)
    (hG : ∀ W, 8*n ≤ W → |G W - F W| ≤ D * W / n) :
    Tendsto (density G) atTop (𝓝 a) ∧
      ∀ W, 8*n ≤ W → |G W - (W : ℝ)^2 * a| ≤ (C+D) * W / n := by
  have he (W : ℕ) (hw : 8*n ≤ W) :
      |G W - (W : ℝ)^2 * a| ≤ (C+D) * W / n := by
    calc
      _ ≤ |G W - F W| + |F W - (W : ℝ)^2 * a| := abs_sub_le _ _ _
      _ ≤ D * W / n + C * W / n := add_le_add (hG W hw) (h W hw)
      _ = _ := by ring
  exact ⟨limit_of_error hn he, he⟩

/-- Upper and lower packing estimates in sufficiently wide cylinders
transfer to the limiting residual with their original constants. -/
theorem packing {a c : ℝ} (ha : Tendsto (density F) atTop (𝓝 a))
    (h : ∀ᶠ W : ℕ in atTop,
      c * ((W : ℝ)/n)^2 ≤ F W ∧ F W ≤ C * ((W : ℝ)/n)^2) :
    c / (n : ℝ)^2 ≤ a ∧ a ≤ C / (n : ℝ)^2 := by
  have he : ∀ᶠ W in atTop, c / (n : ℝ)^2 ≤ density F W ∧ density F W ≤ C / (n : ℝ)^2 := by
    filter_upwards [h, eventually_gt_atTop 0] with W hw hp
    unfold density
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    rw [div_pow] at hw
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    simpa only [mul_div_assoc] using hw
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ha (he.mono fun _ h' ↦ h'.1),
    le_of_tendsto_of_tendsto ha tendsto_const_nhds (he.mono fun _ h' ↦ h'.2)⟩

end
end Casimir.Area
