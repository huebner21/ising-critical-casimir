import Casimir.Midpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
Six-edge differentiation for the reflected four-point comparison.
The field input is local differentiability in the six length coordinates,
positive value, a scaling degree and the folded sign near the regular shape.
-/
namespace Casimir.Tetra
open Filter Topology
noncomputable section

abbrev Edges := Fin 6 → ℝ
def axis (i : Fin 6) : Edges := Pi.single i 1

/-- All six unit changes together give uniform dilation. -/
theorem axes : (∑ i, axis i) = (1 : Edges) := by
  ext j
  simp [Finset.sum_apply, axis, Pi.single_apply]

/-- Points (0,±1/2,0), (h,0,±s/2) give five unit edges.
Reflection of the last point gives a sixth squared distance of three. -/
theorem squared_lengths {s h : ℝ} (hh : 4*h^2 = 3-s^2) :
    h^2 + (1/2 : ℝ)^2 + (s/2)^2 = 1 ∧
    (2*h)^2 + s^2 = 3 := by
  constructor <;> linarith

/-- The nonzero radial derivative forbids simultaneous minima on all axes. -/
theorem strict_fold {F : Edges → ℝ} {B Δ : ℝ}
    (hF : DifferentiableAt ℝ F 1) (hp : 0 < F 1) (hd : 0 < Δ)
    (radial : ∀ᶠ t : ℝ in 𝓝 1, F (t • (1 : Edges)) = t ^ (-4*Δ) * F 1)
    (fold : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, B ≤ F (1 + t • axis i)) :
    B < F 1 := by
  by_contra! h
  let L := fderiv ℝ F 1
  have diff : HasFDerivAt F L 1 := hF.hasFDerivAt
  have edge (i : Fin 6) : L (axis i) = 0 := by
    have d : HasDerivAt (fun t : ℝ => 1 + t • axis i) (axis i) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add (1 : Edges))
    have at0 : HasFDerivAt F L (1 + (0 : ℝ) • axis i) := by simpa using diff
    have hmin : IsLocalMin (F ∘ (fun t : ℝ => 1 + t • axis i)) 0 := by
      filter_upwards [fold i] with t ht
      simpa [Function.comp_def] using h.trans ht
    exact hmin.hasDerivAt_eq_zero (at0.comp_hasDerivAt 0 d)
  have hz : L 1 = 0 := by
    rw [← axes, map_sum]
    exact Finset.sum_eq_zero fun i _ => edge i
  have d : HasDerivAt (fun t : ℝ => t • (1 : Edges)) (1 : Edges) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (1 : Edges)
  have at1 : HasFDerivAt F L ((1 : ℝ) • (1 : Edges)) := by simpa using diff
  have hr : HasDerivAt (fun t : ℝ => t ^ (-4*Δ) * F 1) ((-4*Δ) * F 1) 1 := by
    simpa using (((hasDerivAt_id' (1 : ℝ)).rpow_const
      (p := -4*Δ) (Or.inl one_ne_zero)).mul_const (F 1))
  have he := (at1.comp_hasDerivAt 1 d).unique (hr.congr_of_eventuallyEq radial)
  rw [hz] at he
  nlinarith [mul_pos hd hp]

end
end Casimir.Tetra

