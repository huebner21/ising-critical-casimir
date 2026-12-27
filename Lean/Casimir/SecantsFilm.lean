import Casimir.Secants

/-!
# Periodic normalization and comparison of the hard-wall forces

The squared-density statistic is taken at half the period. For the walls
the discrete convexity of the **difference** is a distinct hypothesis,
supplied by the mixed-field argument.
-/

open Filter Topology
namespace Casimir.Secants
noncomputable section

/-- The order-two density moment gives only the even periods. A decreasing
residual between consecutive even periods is enough. -/
theorem even_bracket {u : ℕ → ℝ} {N : ℕ}
    (hu : AntitoneOn u {i | N ≤ i}) :
    ∀ᶠ n : ℕ in atTop,
      u (2 * (idx (1/2) n + 1)) ≤ u n ∧ u n ≤ u (2 * idx (1/2) n) := by
  filter_upwards [(tendsto_idx (show (0:ℝ) < 1/2 by norm_num)).eventually
    (eventually_ge_atTop N)] with n hn
  have hm : 2 * idx (1/2) n ≤ n := by
    have lhs : (idx (1/2) n : ℝ) ≤ 1/2 * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have : (2 : ℝ) * (idx (1/2) n : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hp : n ≤ 2 * (idx (1/2) n + 1) := by
    have rhs : (1:ℝ)/2 * n < (idx (1/2) n : ℝ) + 1 := Nat.lt_floor_add_one _
    have : (n : ℝ) ≤ 2 * ((idx (1/2) n : ℝ) + 1) := by linarith
    exact_mod_cast this
  have hN : N ≤ 2 * idx (1/2) n := by omega
  exact ⟨hu (hN.trans hm) ((hN.trans hm).trans hp) hp, hu hN (hN.trans hm) hm⟩

theorem even_to_all {u : ℕ → ℝ} {N : ℕ} {a : ℝ}
    (hu : AntitoneOn u {i | N ≤ i})
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u (2*n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u n) atTop (𝓝 (4*a)) := by
  have h' := shifted_scale (v := fun n ↦ u (2*n)) h
    (show (0:ℝ) < 1/2 by norm_num)
  rw [show (4*a) = a/(1/2)^2 by ring]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h' 1) (h' 0)
  · filter_upwards [even_bracket hu] with n hn
    exact mul_le_mul_of_nonneg_left hn.1 (sq_nonneg _)
  · filter_upwards [even_bracket hu] with n hn
    exact mul_le_mul_of_nonneg_left hn.2 (sq_nonneg _)

/-- Both factors are explicit. The period is twice the separation, and
discrete differentiation gives a further factor two. -/
theorem periodic_force_limit {u : ℕ → ℝ} {N : ℕ} {a : ℝ}
    (hv : ConvexFrom u N) (hu : AntitoneOn u {i | N ≤ i})
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u (2*n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^3 * (u n - u (n+1))) atTop (𝓝 (8*a)) := by
  rw [show 8*a = 2*(4*a) by ring]
  exact force_limit hv (even_to_all hu h)


theorem residual_difference {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * v n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * (u n - v n)) atTop (𝓝 (a-b)) := by
  simpa only [mul_sub] using hu.sub hv

/-- Here u is the signed opposite-wall residual, v the like-wall residual. -/
theorem strict_order {u v : ℕ → ℝ} {a b c : ℝ} {N : ℕ}
    (hd : ConvexFrom (fun n ↦ u n - v n) N)
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * u n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * v n) atTop (𝓝 b))
    (hc : 0 < c)
    (hl : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * (u n - v n)) :
    b < a ∧ Tendsto (fun n : ℕ ↦ (n : ℝ)^3 * ((u n - u (n+1)) - (v n - v (n+1))))
      atTop (𝓝 (2 * (a-b))) := by
  have h := residual_difference hu hv
  refine ⟨sub_pos.mp (hc.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds h hl)), ?_⟩
  apply (force_limit hd h).congr'
  exact Eventually.of_forall fun n ↦ by ring

/-- Even periods suffice for the order result as well, without any limit. -/
theorem even_order {u : ℕ → ℝ} {N : ℕ} {c C : ℝ}
    (hu : AntitoneOn u {i | N ≤ i}) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * u (2*n) ∧ (n : ℝ)^2 * u (2*n) ≤ C) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * u n ∧ (n : ℝ)^2 * u n ≤ 16*C := by
  have hm := tendsto_idx (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [even_bracket hu, hm.eventually h, ((tendsto_add_atTop_nat 1).comp hm).eventually h,
    hm.eventually (eventually_ge_atTop 1)] with n hb hl hh h1
  let m := idx (1/2) n
  have hp : (0 : ℝ) < m := by exact_mod_cast h1
  have had : (m : ℝ) ≤ 1/2 * n := Nat.floor_le (by positivity)
  have hlo : (1:ℝ)/2 * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hma : (m : ℝ) + 1 ≤ n := by linarith
  have hmb : (n : ℝ) ≤ 4*m := by linarith
  change c ≤ ((m+1 : ℕ) : ℝ)^2 * u (2*(m+1)) ∧ _ at hh
  have hp1 : 0 < u (2*(m+1)) := pos_of_mul_pos_right (hc.trans_le hh.1) (sq_nonneg _)
  have hp2 : 0 < u (2*m) := pos_of_mul_pos_right (hc.trans_le hl.1) (sq_nonneg _)
  constructor
  · refine hh.1.trans ((mul_le_mul_of_nonneg_right ?_ hp1.le).trans
      (mul_le_mul_of_nonneg_left hb.1 (sq_nonneg _)))
    rw [Nat.cast_add_one]
    exact pow_le_pow_left₀ (by positivity) hma _
  · calc
      _ ≤ (n : ℝ)^2 * u (2*m) := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)
      _ ≤ (4*(m : ℝ))^2 * u (2*m) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmb _) hp2.le
      _ = 16 * ((m : ℝ)^2 * u (2*m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl.2 (by norm_num)

theorem periodic_force_order {u : ℕ → ℝ} {N : ℕ} {c C : ℝ}
    (hv : ConvexFrom u N) (hu : AntitoneOn u {i | N ≤ i}) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * u (2*n) ∧ (n : ℝ)^2 * u (2*n) ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      b < (n : ℝ)^3 * (u n - u (n+1)) ∧ (n : ℝ)^3 * (u n - u (n+1)) < 8*(16*C) :=
  force_order hv hc (even_order hu hc h)

end
end Casimir.Secants
