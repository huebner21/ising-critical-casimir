import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Comparison between unrelated meshes. All sequences here are area-normalized
and already rescaled by the square of the thickness. A fixed aspect ratio L
requires a single (possibly very large) threshold, uniform in *both* mesh
indices. No rate in the observation hypotheses is needed.
-/
open Filter Topology
namespace Casimir.Mesh
noncomputable section

/-- Receiving mesh with room for a collar of relative width 1/(2L).
The inner gap after enlarging each side by floor(k/L) is exactly k. -/
def receiver (L k : ℕ) := k + 2 * (k / L)

theorem room {L k : ℕ} (hL : 10 ≤ L) (hk : 4 * L ≤ k) :
    k ≤ receiver L k ∧ receiver L k ≤ 2 * k ∧
    receiver L k ≤ 2 * L * (k / L) ∧
    receiver L k - 2 * (k / L) = k := by
  have ha := Nat.mul_div_le k L
  have hb := Nat.lt_div_mul_add (a := k) (show 0 < L by omega)
  have hc := Nat.mul_le_mul_right (k / L) hL
  rw [Nat.mul_comm (k / L)] at hb
  unfold receiver
  rw [Nat.mul_assoc]
  omega

theorem enlarge {L k : ℕ} (hL : 10 ≤ L) :
    ((L : ℝ) + 4) * receiver L k ≤ ((L : ℝ) + 8) * k := by
  have h : (L : ℝ) * (k / L : ℕ) ≤ k := by exact_mod_cast Nat.mul_div_le k L
  have ha : (10 : ℝ) ≤ L := by exact_mod_cast hL
  unfold receiver
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (k/L))]

/-- Comparison after bounding the approximation error by a fixed perimeter
cost. The receiver can belong to a second bulk model. -/
def Compare (x y : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ L : ℕ, 10 ≤ L → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    (L : ℝ)^2 * x n ≤
      (((L : ℝ) + 4) * receiver L k / (k : ℝ))^2 * y k + C * L

theorem estimate {x y : ℕ → ℝ} {C B : ℝ} (h : Compare x y C)
    (hy : ∀ᶠ k in atTop, 0 ≤ y k ∧ y k ≤ B) {L : ℕ} (hL : 10 ≤ L) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, x n - y k ≤ (24*B+C) / L := by
  obtain ⟨N,hn⟩ := h L hL
  obtain ⟨K,hk⟩ := eventually_atTop.1 hy
  refine ⟨max (max K N) 1, ?_⟩
  intro n hn' k hk'
  obtain ⟨ha,hb⟩ := hk k (by omega)
  have hc := hn n (by omega) k (by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hd : ((L : ℝ)+4) * receiver L k / (k : ℝ) ≤ L+8 :=
    (div_le_iff₀ hkr).2 (enlarge hL)
  have hf := hc.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) ha) _)
  have ha' : (16*(L : ℝ)+64) * y k ≤ 24*L*B :=
    mul_le_mul (by linarith) hb ha (by positivity)
  apply (le_div_iff₀ hp).2
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hf,ha']

theorem small {x y : ℕ → ℝ} {C B : ℝ} (h : Compare x y C)
    (hy : ∀ᶠ k in atTop, 0 ≤ y k ∧ y k ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ k ≥ N, x n - y k < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((24*B+C)/ε)
  obtain ⟨N,hN⟩ := estimate h hy (L := m+10) (by omega)
  refine ⟨N, fun n hn k hk ↦ (hN n hn k hk).trans_lt ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < ((m+10 : ℕ) : ℝ))).2
  push_cast
  nlinarith [(div_lt_iff₀ he).1 hm]

theorem convergence {x : ℕ → ℝ} {C B : ℝ}
    (h : Compare x x C) (hx : ∀ᶠ k in atTop, 0 ≤ x k ∧ x k ≤ B) :
    ∃ a : ℝ, Tendsto x atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,hN⟩ := small h hx he
  refine ⟨N, fun n hn k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN k hk n hn], hN n hn k hk⟩

theorem oriented {x y : ℕ → ℝ} {C B a b : ℝ} (h : Compare x y C)
    (hy : ∀ᶠ k in atTop, 0 ≤ y k ∧ y k ≤ B)
    (hx' : Tendsto x atTop (𝓝 a)) (hy' : Tendsto y atTop (𝓝 b)) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨N,hN⟩ := small h hy he
  have hh : a - b ≤ ε := le_of_tendsto (hx'.sub hy')
    (eventually_atTop.2 ⟨N, fun k hk ↦ (hN k hk k hk).le⟩)
  linarith

theorem universality {x y : ℕ → ℝ} {C D B E a b : ℝ}
    (h : Compare x y C) (g : Compare y x D)
    (hx : ∀ᶠ k in atTop, 0 ≤ x k ∧ x k ≤ E)
    (hy : ∀ᶠ k in atTop, 0 ≤ y k ∧ y k ≤ B)
    (hx' : Tendsto x atTop (𝓝 a)) (hy' : Tendsto y atTop (𝓝 b)) : a = b :=
  le_antisymm (oriented h hy hx' hy') (oriented g hx hy' hx')
end
end Casimir.Mesh
