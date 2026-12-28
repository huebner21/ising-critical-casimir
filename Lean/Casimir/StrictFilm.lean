import Casimir.Slab

/-!
# Strict limiting ratio for the two wall forces

The mesh comparisons yield the residual limits. Convexity of the residual
difference then controls the error in removing the slab. The slab gain is
uniform in q, while the thickness threshold may depend on q.
-/
namespace Casimir.StrictFilm
open Filter Topology Casimir.Secants Casimir.Limit

/-- The strict bound holds for the limiting ratio of the actual forward
differences. The common cubic scaling cancels at every positive thickness. -/
theorem limiting_ratio {plus minus : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (hp : Input plus) (hm : Input minus)
    (hcp : ConvexFrom plus N) (hcm : ConvexFrom minus N)
    (hcd : ConvexFrom (fun k ↦ minus k - plus k) 1) (hc : 0 < c)
    (hslab : ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      c ≤ (n : ℝ)^2 * (minus (Slab.thin q n) - plus (Slab.thin q n) - minus (2*n))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 3*b/4-a ≥ c/2 ∧ 4/3 < b/a ∧
      Tendsto (scaled plus) atTop (𝓝 a) ∧ Tendsto (scaled minus) atTop (𝓝 b) ∧
      Tendsto (drop plus) atTop (𝓝 (2*a)) ∧ Tendsto (drop minus) atTop (𝓝 (2*b)) ∧
      Tendsto (fun n ↦ drop minus n / drop plus n) atTop (𝓝 (b/a)) ∧
      Tendsto (fun n ↦ (minus n - minus (n+1)) / (plus n - plus (n+1))) atTop (𝓝 (b/a)) := by
  obtain ⟨a, ha, pa⟩ := residual hp
  obtain ⟨b, hb, mb⟩ := residual hm
  have hg : Tendsto (drop (fun k ↦ minus k - plus k)) atTop (𝓝 (2*(b-a))) :=
    force_limit hcd (residual_difference mb pa)
  have hu : ∀ᶠ n in atTop, drop (fun k ↦ minus k - plus k) n ≤ 2*b+1 :=
    (hg.eventually_lt_const (show 2*(b-a) < 2*b+1 by linarith)).mono fun _ h ↦ h.le
  have hgap := Slab.remove (M := minus) (by positivity : 0 < 2*b+1) hc hcd hu hslab
  obtain ⟨hgain, hstrict⟩ := Slab.strict_ratio ha (half_pos hc) pa mb hgap
  have hplus : Tendsto (drop plus) atTop (𝓝 (2*a)) := force_limit hcp pa
  have hminus : Tendsto (drop minus) atTop (𝓝 (2*b)) := force_limit hcm mb
  have hratio : Tendsto (fun n ↦ drop minus n / drop plus n) atTop (𝓝 (b/a)) := by
    simpa only [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      hminus.div hplus (by positivity)
  refine ⟨a, b, ha, hb, hgain, hstrict, pa, mb, hplus, hminus, hratio, hratio.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (by positivity : (n : ℝ)^3 ≠ 0)

end Casimir.StrictFilm
