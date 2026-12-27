import Casimir.Secants
import Casimir.Area

/-!
# Simultaneous width and thickness limit

For any positive sequence of widths with n / W(n) → 0, the area estimate
controls each shifted secant at relative thickness t. Arbitrary wall arrays
sandwiched at a fixed shift then inherit the same force amplitude, provided
their signed residuals are convex in each row.
-/

open Filter Topology
namespace Casimir.Secants
noncomputable section

variable {W : ℕ → ℕ} {H V : ℕ → ℕ → ℝ} {a C t : ℝ} {u : ℕ → ℝ}

/-- H w m is the unnormalized statistic at width w and separation m. -/
def Perimeter (H : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ w m : ℕ, 0 < m → 8*m ≤ w →
    |H w m - (w : ℝ)^2 * u m| ≤ C * w / m

/-- Per-area value of the reference statistic. -/
def refAt (H : ℕ → ℕ → ℝ) (W : ℕ → ℕ) (n m : ℕ) : ℝ :=
  H (W n) m / (W n : ℝ)^2

theorem error_at_scale (ha : Perimeter H u C) (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < W n)
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ) / W n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * (refAt H W n (idx t n + k) - u (idx t n + k)))
      atTop (𝓝 0) := by
  let m (n : ℕ) := idx t n + k
  have hm : Tendsto m atTop atTop := (tendsto_add_atTop_nat k).comp (tendsto_idx ht)
  have hk : Tendsto (fun n : ℕ ↦ (k : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 t) := by
    simpa [ratio, m, add_div] using (tendsto_ratio ht).add hk
  have hrw := (hr.mul hw).const_mul 8
  have hsmall := hrw.eventually_lt_const (show 8*(t*0) < 1 by simp)
  have hzero : Tendsto (fun n : ℕ ↦ C / ((m n : ℝ)/n) * ((n : ℝ)/W n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := C)).div hr ht.ne').mul hw
  suffices hh : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^2 * (refAt H W n (m n) - u (m n))| ≤
      C / ((m n : ℝ)/n) * ((n : ℝ)/W n) by
    have hz := hzero.neg
    rw [neg_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hz hzero
      (hh.mono fun _ h' ↦ (abs_le.mp h').1) (hh.mono fun _ h' ↦ (abs_le.mp h').2)
  filter_upwards [hsmall, hp, hm.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hl hW hM hn
  have hN : (n : ℝ) ≠ 0 := by positivity
  have hB : 8 * m n ≤ W n := by
    have hh : (8:ℝ) * m n / W n < 1 := by
      have he : (8:ℝ) * m n / W n = 8 * ((m n : ℝ) / n * ((n : ℝ) / W n)) := by
        field_simp
      rw [he]
      exact hl
    rw [div_lt_iff₀ (by positivity), one_mul] at hh
    exact_mod_cast hh.le
  have hbound := (Area.density_error_iff (F := fun w ↦ H w (m n)) hW).mpr
    (ha (W n) (m n) hM hB)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg (n : ℝ))).trans_eq ?_
  unfold Area.radius
  field_simp

theorem scale_at_width (ha : Perimeter H u C) (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < W n)
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ) / W n) atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u n) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * refAt H W n (idx t n + k)) atTop (𝓝 (a/t^2)) := by
  simpa only [zero_add, mul_sub, sub_add_cancel] using
    (error_at_scale ha ht hp hw k).add (shifted_scale h ht k)

/-- Simultaneous wall limit under a fixed shift k (four in the paper).
Here V is already normalized per area. Each row may choose its own walls. -/
theorem wide_wall {N k : ℕ}
    (ha : Perimeter H u C)
    (hp : ∀ᶠ n in atTop, 0 < W n)
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ) / W n) atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u n) atTop (𝓝 a))
    (hv : ∀ᶠ n in atTop, ConvexFrom (V n) N)
    (hs : ∀ᶠ n in atTop, ∀ m ≥ N, refAt H W n (m+k) ≤ V n m ∧ V n m ≤ refAt H W n m) :
    Tendsto (force V) atTop (𝓝 (2*a)) := by
  refine force_limit_rows hv ?_
  intro t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scale_at_width ha ht hp hw h k) (scale_at_width ha ht hp hw h 0)
  · filter_upwards [hs, (tendsto_idx ht).eventually (eventually_ge_atTop N)] with n hb hm
    exact mul_le_mul_of_nonneg_left (hb _ hm).1 (sq_nonneg _)
  · filter_upwards [hs, (tendsto_idx ht).eventually (eventually_ge_atTop N)] with n hb hm
    exact mul_le_mul_of_nonneg_left (hb _ hm).2 (sq_nonneg _)

/-- Free sides. D is the bulk pressure minus the pressure of the finite-width
stationary cylinder. Here f is already the scaled force using that cylinder
pressure. The equivalence uses both sides of the seam estimate. -/
theorem free_subtraction {f D : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop (𝓝 a))
    (hD : ∀ᶠ n in atTop, c / W n ≤ D n ∧ D n ≤ C / W n) :
    Tendsto (fun n : ℕ ↦ f n - (n : ℝ)^3 * D n) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)^3 / W n) atTop (𝓝 0) := by
  have hb : ∀ᶠ n : ℕ in atTop, c * ((n : ℝ)^3 / W n) ≤ (n : ℝ)^3 * D n ∧
      (n : ℝ)^3 * D n ≤ C * ((n : ℝ)^3 / W n) := by
    filter_upwards [hD] with n hn
    have hn' : 0 ≤ (n : ℝ)^3 := by positivity
    constructor
    · rw [← mul_div_assoc, mul_comm c ((n : ℝ)^3), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hn.1 hn'
    · rw [← mul_div_assoc, mul_comm C ((n : ℝ)^3), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hn.2 hn'
  constructor
  · intro h
    have hd : Tendsto (fun n : ℕ ↦ (n : ℝ)^3 * D n) atTop (𝓝 0) := by
      simpa only [sub_sub_cancel, sub_self] using hf.sub h
    have hdiv := hd.div_const c
    rw [zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hb] with n hn
    exact (le_div_iff₀' hc).mpr hn.1
  · intro h
    have hlo := h.const_mul c
    have hhi := h.const_mul C
    rw [mul_zero] at hlo hhi
    have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hb.mono fun _ hn ↦ hn.1) (hb.mono fun _ hn ↦ hn.2)
    simpa only [sub_zero] using hf.sub hd

/-- Periodic sides. The O(W⁻³) cylinder pressure error vanishes after
scaling the force if n / W tends to zero. -/
theorem periodic_subtraction {f D : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 a))
    (hw : Tendsto (fun n : ℕ ↦ (n : ℝ) / W n) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, |D n| ≤ C / (W n : ℝ)^3) :
    Tendsto (fun n : ℕ ↦ f n - (n : ℝ)^3 * D n) atTop (𝓝 a) := by
  have hhi := (hw.pow 3).const_mul C
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] at hhi
  have hlo := hhi.neg
  rw [neg_zero] at hlo
  have hb : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * D n| ≤ C * ((n : ℝ)/W n)^3 := by
    filter_upwards [hD] with n hn
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^3), div_pow, ← mul_div_assoc, mul_comm C ((n : ℝ)^3), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hb.mono fun _ hn ↦ (abs_le.mp hn).1) (hb.mono fun _ hn ↦ (abs_le.mp hn).2)
  simpa only [sub_zero] using hf.sub hd

end
end Casimir.Secants

