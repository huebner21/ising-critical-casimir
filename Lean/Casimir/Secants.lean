import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Discrete differentiation of the film residual

Convexity is required only on a tail. For the simultaneous width and thickness
limits, each row may use different boundary data. Its secants use one fixed
choice of that data. Neither differentiability nor a rate is needed.
-/

open Filter Topology
namespace Casimir.Secants
noncomputable section

/-- Discrete convexity from index N onward. -/
def ConvexFrom (v : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ k ≥ N, v (k+1) - v (k+2) ≤ v k - v (k+1)

/-- The forward difference is a supporting slope on both sides. -/
theorem support {v : ℕ → ℝ} {N n m : ℕ}
    (hv : ConvexFrom v N) (hn : N ≤ n) (hm : N ≤ m) :
    v n - v m ≤ ((m : ℝ) - n) * (v n - v (n+1)) := by
  have ha := antitoneOn_nat_Ici_of_succ_le
    (f := fun i ↦ v i - v (i+1)) (k := N) hv
  rcases le_total n m with h | h
  · induction m, h using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have hk := hn.trans h
      have hh := ha hn hk h
      dsimp only at hh
      push_cast
      linarith [ih hk]
  · revert hm
    induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ k h ih =>
      intro hk
      have hh := ha hk hn h.le
      dsimp only at hh
      specialize ih (Nat.le_succ_of_le hk)
      push_cast at ih
      linarith

/-- Rounded secant endpoint at relative thickness t. -/
def idx (t : ℝ) (n : ℕ) : ℕ := ⌊t * (n : ℝ)⌋₊

def ratio (t : ℝ) (n : ℕ) : ℝ := (idx t n : ℝ) / n

/-- Thickness n cubed times the forward drop in the n-th row. -/
def force (V : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)^3 * (V n n - V n (n+1))

theorem tendsto_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (ratio t) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop

theorem tendsto_idx {t : ℝ} (ht : 0 < t) : Tendsto (idx t) atTop atTop :=
  tendsto_nat_floor_mul_atTop t ht

/-- Compare a trial value b to the force. The multiplier on the right
has the sign of t − 1 for all sufficiently large n when t ≠ 1. -/
theorem test_force {V : ℕ → ℕ → ℝ} {N : ℕ}
    (hv : ∀ᶠ n : ℕ in atTop, ConvexFrom (V n) N)
    {t b : ℝ} (ht : 0 < t)
    (htest : ∀ᶠ n : ℕ in atTop,
      (ratio t n - 1) * b < (n : ℝ)^2 * V n n - (n : ℝ)^2 * V n (idx t n)) :
    ∀ᶠ n : ℕ in atTop, (ratio t n - 1) * b < (ratio t n - 1) * force V n := by
  filter_upwards [hv, htest, eventually_ge_atTop N, (tendsto_idx ht).eventually
    (eventually_ge_atTop N), eventually_gt_atTop 0] with n h hn hN hm hn₀
  refine hn.trans_le ?_
  calc
    _ = (n : ℝ)^2 * (V n n - V n (idx t n)) := by ring
    _ ≤ (n : ℝ)^2 * ((↑(idx t n) - (n : ℝ)) * (V n n - V n (n+1))) :=
      mul_le_mul_of_nonneg_left (support h hN hm) (sq_nonneg _)
    _ = _ := by
      have : (n : ℝ) ≠ 0 := by positivity
      unfold force ratio
      field_simp

/-- The two limiting secants meet at exactly 2a. -/
theorem tendsto_secant (a : ℝ) :
    Tendsto (fun t : ℝ ↦ a * (t + 1) / t^2) (𝓝 1) (𝓝 (2*a)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝 1) (𝓝 1) := tendsto_id
  have h := ((ht.add_const 1).const_mul a).div (ht.pow 2) (by norm_num)
  convert h using 2
  ring

theorem limit_test {V : ℕ → ℕ → ℝ} {a b t : ℝ} {N : ℕ}
    (hv : ∀ᶠ n : ℕ in atTop, ConvexFrom (V n) N)
    (ht : 0 < t)
    (hmid : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * V n n) atTop (𝓝 a))
    (hside : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * V n (idx t n)) atTop (𝓝 (a/t^2)))
    (hb : (t - 1) * b < (t - 1) * (a * (t + 1) / t^2)) :
    ∀ᶠ n : ℕ in atTop, (ratio t n - 1) * b < (ratio t n - 1) * force V n := by
  apply test_force hv ht
  have he : (t - 1) * (a * (t + 1) / t^2) = a - a/t^2 := by
    field_simp
    ring
  rw [he] at hb
  exact Tendsto.eventually_lt
    (((tendsto_ratio ht).sub_const 1).mul_const b) (hmid.sub hside) hb

/-- Discrete differentiation for a triangular array, e.g. a different wall
pattern at each n. Relative separations in the same row must have the
specified limiting residual. -/
theorem force_limit_rows {V : ℕ → ℕ → ℝ} {a : ℝ} {N : ℕ}
    (hv : ∀ᶠ n : ℕ in atTop, ConvexFrom (V n) N)
    (h : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * V n (idx t n)) atTop (𝓝 (a/t^2))) :
    Tendsto (force V) atTop (𝓝 (2*a)) := by
  have hmid : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * V n n) atTop (𝓝 a) := by
    simpa [idx] using h 1 zero_lt_one
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hex : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t ∧ b < a * (t + 1) / t^2 :=
      (show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
        (((tendsto_secant a).eventually_const_lt hb).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, h1, hb'⟩ := hex.exists
    have ht := zero_lt_one.trans h1
    have hcomp := limit_test hv ht hmid (h t ht)
      (mul_lt_mul_of_pos_left hb' (sub_pos.mpr h1))
    filter_upwards [hcomp, (tendsto_ratio ht).eventually_const_lt h1] with n hn hr
    exact lt_of_mul_lt_mul_left hn (sub_nonneg.mpr hr.le)
  · intro b hb
    have hex : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 ∧ 0 < t ∧ a * (t + 1) / t^2 < b :=
      (show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin).and
        (((eventually_gt_nhds zero_lt_one).and
          ((tendsto_secant a).eventually_lt_const hb)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, h1, ht, hb'⟩ := hex.exists
    have hcomp := limit_test hv ht hmid (h t ht)
      (mul_lt_mul_of_neg_left hb' (sub_neg.mpr h1))
    filter_upwards [hcomp, (tendsto_ratio ht).eventually_lt_const h1] with n hn hr
    by_contra! hcontra
    exact hn.not_ge (mul_le_mul_of_nonpos_left hcontra (sub_nonpos.mpr hr.le))

/-- Evaluate a fixed limiting residual at a rounded relative separation
with a bounded additive offset. -/
theorem shifted_scale {v : ℕ → ℝ} {a t : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * v n) atTop (𝓝 a))
    (ht : 0 < t) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * v (idx t n + k)) atTop (𝓝 (a/t^2)) := by
  have hm : Tendsto (fun n ↦ idx t n + k) atTop atTop :=
    (tendsto_add_atTop_nat k).comp (tendsto_idx ht)
  have hk : Tendsto (fun n : ℕ ↦ (k : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n ↦ ((idx t n + k : ℕ) : ℝ) / n) atTop (𝓝 t) := by
    simpa [ratio, add_div] using (tendsto_ratio ht).add hk
  apply ((h.comp hm).div (hr.pow 2) (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_gt_atTop 0)] with n hn hm'
  change ((idx t n + k : ℕ) : ℝ)^2 * v (idx t n + k) /
      (((idx t n + k : ℕ) : ℝ) / n)^2 = (n : ℝ)^2 * v (idx t n + k)
  have hi : ((idx t n + k : ℕ) : ℝ) ≠ 0 := by positivity
  have hj : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Monotone density theorem at power two, with no smoothness hypothesis. -/
theorem force_limit {v : ℕ → ℝ} {a : ℝ} {N : ℕ}
    (hv : ConvexFrom v N)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * v n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^3 * (v n - v (n+1))) atTop (𝓝 (2*a)) :=
  force_limit_rows (V := fun _ ↦ v) (Eventually.of_forall fun _ ↦ hv)
    (fun _ ht ↦ shifted_scale h ht 0)

/-- Route for a sandwich between a limiting hard wall and a fixed shift
of that wall with errors vanishing on the residual scale. -/
theorem force_limit_shifted {V : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {a : ℝ} {N k : ℕ}
    (hv : ∀ᶠ n : ℕ in atTop, ConvexFrom (V n) N)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * v n) atTop (𝓝 a))
    (hs : ∀ t : ℝ, 0 < t → ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ)^2 * v (idx t n+k) - E n ≤ (n : ℝ)^2 * V n (idx t n) ∧
        (n : ℝ)^2 * V n (idx t n) ≤ (n : ℝ)^2 * v (idx t n) + E n) :
    Tendsto (force V) atTop (𝓝 (2*a)) := by
  apply force_limit_rows hv
  intro t ht
  obtain ⟨E, hE, hbounds⟩ := hs t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _
    (hbounds.mono (fun _ h' ↦ h'.1)) (hbounds.mono (fun _ h' ↦ h'.2))
  · simpa only [sub_zero] using (shifted_scale h ht k).sub hE
  · simpa only [add_zero] using (shifted_scale h ht 0).add hE

/-- A one-parameter bound given just the order estimate. -/
theorem order_test {V : ℕ → ℕ → ℝ} {c C b t : ℝ} {N : ℕ}
    (hv : ∀ᶠ n : ℕ in atTop, ConvexFrom (V n) N)
    (ht : 0 < t)
    (hmid : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * V n n)
    (hside : ∀ᶠ n : ℕ in atTop, (idx t n : ℝ)^2 * V n (idx t n) ≤ C)
    (hb : (t - 1) * b < c - C/t^2) :
    ∀ᶠ n : ℕ in atTop, (ratio t n - 1) * b < (ratio t n - 1) * force V n := by
  apply test_force hv ht
  have hC : Tendsto (fun n ↦ C / (ratio t n)^2) atTop (𝓝 (C/t^2)) :=
    tendsto_const_nhds.div ((tendsto_ratio ht).pow 2) (by positivity)
  have he := (((tendsto_ratio ht).sub_const 1).mul_const b).eventually_lt
    (hC.const_sub c) hb
  filter_upwards [he, hmid, hside, eventually_gt_atTop 0,
    (tendsto_idx ht).eventually (eventually_gt_atTop 0)] with n hn hm hs hn₀ hi
  refine hn.trans_le (sub_le_sub hm ?_)
  rw [le_div_iff₀ (by unfold ratio; positivity : 0 < (ratio t n)^2)]
  have hj : (n : ℝ) ≠ 0 := by positivity
  convert hs using 1
  unfold ratio
  field_simp

/-- Two-sided bounds for d³ times the force for an array. This also covers
the iterated-limit case by taking all the rows equal. -/
theorem force_order_rows {V : ℕ → ℕ → ℝ} {c C : ℝ} {N : ℕ}
    (hv : ∀ᶠ n : ℕ in atTop, ConvexFrom (V n) N)
    (hc : 0 < c)
    (hmid : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * V n n)
    (hside : ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, (idx t n : ℝ)^2 * V n (idx t n) ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, b < force V n ∧ force V n < 8*C := by
  have hC : Tendsto (fun t : ℝ ↦ C / t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  obtain ⟨t, h1, ht'⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and (hC.eventually_lt_const hc)).exists
  have ht := zero_lt_one.trans h1
  let b := (c - C/t^2) / 2 / (t-1)
  have hb : (t - 1) * b < c - C/t^2 := by
    unfold b
    rw [mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr h1))]
    linarith
  refine ⟨b, div_pos (half_pos (sub_pos.mpr ht')) (sub_pos.mpr h1), ?_⟩
  have hlo := order_test hv ht hmid (hside t ht) hb
  have ht2 : (0 : ℝ) < 1/2 := by norm_num
  have hu : (1/2 - 1) * (8*C) < c - C/(1/2)^2 := by
    norm_num
    linarith
  have hhi := order_test hv ht2 hmid (hside (1/2) ht2) hu
  filter_upwards [hlo, hhi, (tendsto_ratio ht).eventually_const_lt h1,
    (tendsto_ratio ht2).eventually_lt_const (show (1:ℝ)/2 < 1 by norm_num)] with n hl hh hr hs
  refine ⟨lt_of_mul_lt_mul_left hl (sub_nonneg.mpr hr.le), ?_⟩
  by_contra! hcontra
  exact hh.not_ge (mul_le_mul_of_nonpos_left hcontra (sub_nonpos.mpr hs.le))

theorem force_order {v : ℕ → ℝ} {c C : ℝ} {N : ℕ}
    (hv : ConvexFrom v N) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * v n ∧ (n : ℝ)^2 * v n ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      b < (n : ℝ)^3 * (v n - v (n+1)) ∧ (n : ℝ)^3 * (v n - v (n+1)) < 8*C :=
  force_order_rows (V := fun _ ↦ v) (Eventually.of_forall fun _ ↦ hv) hc
    (h.mono (fun _ h' ↦ h'.1))
    (fun _ ht ↦ (tendsto_idx ht).eventually (h.mono (fun _ h' ↦ h'.2)))

end
end Casimir.Secants
