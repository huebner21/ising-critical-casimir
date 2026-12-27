import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Screening at arbitrary inverse powers of the observation precision

The local estimate uses exponent `3 * k`. The cubic crossing bound then
gives exponent `k` for the whole separator under the true observation law.
The pointwise bound may hold for the maximum over all assignment pairs.
-/

namespace Casimir.Screen
open Finset MeasureTheory ProbabilityTheory

/-- Convert a scale ratio to a precision bound before summing patches. -/
theorem crossing_power (k : ℕ) {ℓ n R c t D : ℝ} (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (hc : 0 < c) (ht : 0 < t) (hR : c * n ≤ R) (hd : (ℓ / n)^3 * t ≤ D) :
    (ℓ / R)^(3*k) ≤ (D / c^3)^k / t^k := by
  have hr := div_le_div_of_nonneg_left hℓ (mul_pos hc hn) hR
  have hi : (ℓ / R)^3 ≤ D / c^3 / t := by
    apply (pow_le_pow_left₀ (div_nonneg hℓ ((mul_pos hc hn).le.trans hR)) hr 3).trans
    rw [mul_comm c n, ← div_div, div_pow, div_right_comm D]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ ht).mpr hd) (by positivity)
  rw [pow_mul, ← div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (div_nonneg hℓ ((mul_pos hc hn).le.trans hR)) _) hi k

variable {Y I : Type*} [MeasurableSpace Y] {μ : Measure Y} [Fintype I]

/-- A finite family of patch errors need not be independent. A common
second moment bound suffices even for an almost sure upper envelope. -/
theorem patch_second_moment {H : Y → ℝ} {e : I → Y → ℝ} {A u : ℝ}
    (hm : AEStronglyMeasurable H μ)
    (hp : ∀ᵐ y ∂μ, 0 ≤ H y ∧ H y ≤ A * ∑ i, e i y)
    (he : ∀ i, Integrable (fun y => (e i y)^2) μ)
    (hu : ∀ i, (∫ y, (e i y)^2 ∂μ) ≤ u^2) :
    MemLp H 2 μ ∧ (∫ y, (H y)^2 ∂μ) ≤ (A * Fintype.card I * u)^2 := by
  let M := Fintype.card I
  have hsum : Integrable (fun y => ∑ i, (e i y)^2) μ :=
    integrable_finset_sum univ (fun i _ => he i)
  have hdom : ∀ᵐ y ∂μ, (H y)^2 ≤ A^2 * M * ∑ i, (e i y)^2 := by
    filter_upwards [hp] with y hy
    apply (pow_le_pow_left₀ hy.1 hy.2 2).trans
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
    simpa [M] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) (fun i => e i y)
  have hint := hsum.const_mul (A^2 * M)
  have hs : Integrable (fun y => (H y)^2) μ := by
    apply hint.mono' (hm.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards [hdom] with y hy
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hs, ?_⟩
  apply (integral_mono_ae hs hint hdom).trans
  rw [integral_const_mul, integral_finset_sum univ (fun i _ => he i)]
  calc
    _ ≤ A^2 * M * ∑ _i : I, u^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hu i)) (by positivity)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; unfold M; ring

/-- With the covariance envelope from patch reveals, both the root mean
square and the mean decay with the prescribed inverse power of precision. -/
theorem screening_power [IsProbabilityMeasure μ] (k : ℕ)
    {H : Y → ℝ} {e : I → Y → ℝ} {B C ℓ n R c t D : ℝ}
    (hℓ : 0 ≤ ℓ) (hn : 0 < n) (hc : 0 < c) (ht : 0 < t) (hR : c * n ≤ R)
    (hd : (ℓ / n)^3 * t ≤ D) (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable H μ)
    (hp : ∀ᵐ y ∂μ, 0 ≤ H y ∧ H y ≤ 8 * B^4 * ∑ i, e i y)
    (he : ∀ i, Integrable (fun y => (e i y)^2) μ)
    (hu : ∀ i, (∫ y, (e i y)^2 ∂μ) ≤ (C * (ℓ / R)^(3*k))^2) :
    MemLp H 2 μ ∧
      (∫ y, (H y)^2 ∂μ) ≤ (8 * B^4 * Fintype.card I * C * (D / c^3)^k / t^k)^2 ∧
      (∫ y, H y ∂μ) ≤ 8 * B^4 * Fintype.card I * C * (D / c^3)^k / t^k := by
  obtain ⟨hL, hs⟩ := patch_second_moment hm hp he hu
  have hR' := (mul_pos hc hn).trans_le hR
  have hscale : 8 * B^4 * Fintype.card I * (C * (ℓ / R)^(3*k)) ≤
      8 * B^4 * Fintype.card I * C * (D / c^3)^k / t^k := by
    rw [← mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (crossing_power k hℓ hn hc ht hR hd) (by positivity)
  have hsq := hs.trans (pow_le_pow_left₀ (by positivity) hscale 2)
  refine ⟨hL, hsq, ?_⟩
  have hv := variance_nonneg H μ
  rw [variance_eq_sub hL] at hv
  exact (sq_le_sq₀ (integral_nonneg_of_ae (hp.mono fun _ hy => hy.1))
    (le_trans (by positivity) hscale)).mp ((sub_nonneg.mp hv).trans hsq)

end Casimir.Screen
