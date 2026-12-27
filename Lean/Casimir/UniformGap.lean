import Casimir.Secants
/-!
A separation uniform over ALL positive film thicknesses. We require
no comparison between meshes and no observation or amplitude premise.
-/
open Filter
namespace Casimir.Secants
noncomputable section

def forward (v : ℕ → ℝ) (d : ℕ) := v d - v (d+1)

/-- The scaled positive tail and monotonicity extend the ratio comparison
to every separation including a single bond. -/
theorem all_gaps {A D : ℕ → ℝ} {a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hA : AntitoneOn A (Set.Ici 1)) (hD : AntitoneOn D (Set.Ici 1))
    (h : ∀ᶠ n : ℕ in atTop, a < (n : ℝ)^3 * A n ∧ (n : ℝ)^3 * A n < C ∧
        c < (n : ℝ)^3 * D n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ 1, 0 < A n ∧ δ * A n ≤ D n := by
  obtain ⟨N,hn⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  have hN := (hn N le_rfl).2
  have apos (n : ℕ) (h1 : 1 ≤ n) : 0 < A n := by
    let m := max n N
    have hm : 1 ≤ m := le_trans h1 (le_max_left _ _)
    have hpos : 0 < (m : ℝ)^3 := by
      have : 0 < m := hm
      positivity
    have hx : 0 < (m : ℝ)^3 * A m := ha.trans (hn m (le_max_right _ _)).1.1
    have hma : 0 < A m := pos_of_mul_pos_right hx hpos.le
    exact hma.trans_le (hA h1 hm (le_max_left _ _))
  have hC := ha.trans ((hn N le_rfl).1.1.trans (hn N le_rfl).1.2.1)
  have hNpos : 0 < (N : ℝ)^3 := by
    have : 0 < N := hN
    positivity
  have hDN : 0 < D N :=
    pos_of_mul_pos_right (hc.trans (hn N le_rfl).1.2.2) hNpos.le
  have ha1 := apos 1 le_rfl
  let δ := min (c / C) (D N / A 1)
  have hδ : 0 < δ := lt_min (div_pos hc hC) (div_pos hDN ha1)
  refine ⟨δ, hδ, fun n h1 => ⟨apos n h1, ?_⟩⟩
  rcases le_total n N with hsmall | hbig
  · have hb : δ * A 1 ≤ D N := (le_div_iff₀ ha1).mp (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left (hA (show (1 : ℕ) ≤ 1 from le_rfl) h1 h1) hδ.le).trans
      (hb.trans (hD h1 hN hsmall))
  · have hb : δ * C ≤ c := (le_div_iff₀ hC).mp (min_le_left _ _)
    have hpos : 0 < (n : ℝ)^3 := by
      have : 0 < n := h1
      positivity
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hn n hbig).1.2.1.le hδ.le).trans
      (hb.trans (hn n hbig).1.2.2.le)

/-- For signed residuals plus and minus, the difference of the two force
magnitudes is the drop of minus - plus. Only two residual order bounds
and their convexity are required. -/
theorem uniform_ratio {plus minus : ℕ → ℝ} {c C b B : ℝ}
    (hp : ConvexFrom plus 1) (hd : ConvexFrom (fun i => minus i - plus i) 1)
    (hc : 0 < c) (hb : 0 < b)
    (h1 : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * plus n ∧ (n : ℝ)^2 * plus n ≤ C)
    (h2 : ∀ᶠ n : ℕ in atTop, b ≤ (n : ℝ)^2 * (minus n - plus n) ∧
        (n : ℝ)^2 * (minus n - plus n) ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ 1,
      0 < forward plus n ∧ (1+δ) * forward plus n ≤ forward minus n := by
  obtain ⟨a,ha,hA⟩ := force_order hp hc h1
  obtain ⟨d,hde,hD⟩ := force_order hd hb h2
  have hpa : AntitoneOn (forward plus) (Set.Ici 1) :=
    antitoneOn_nat_Ici_of_succ_le hp
  have hda : AntitoneOn (forward (fun i => minus i - plus i)) (Set.Ici 1) :=
    antitoneOn_nat_Ici_of_succ_le hd
  obtain ⟨δ,hδ,hi⟩ := all_gaps (C := 8*C) ha hde hpa hda
    ((hA.and hD).mono fun _ hh => ⟨hh.1.1, hh.1.2, hh.2.1⟩)
  refine ⟨δ,hδ,fun n hn => ⟨(hi n hn).1,?_⟩⟩
  have hw := (hi n hn).2
  unfold forward at hw ⊢
  linarith
end
end Casimir.Secants
