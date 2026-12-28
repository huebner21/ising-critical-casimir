import Casimir.Midpoint

/-!
Remove the central slab, then compare limiting wall amplitudes.
An eventual estimate at each fixed aspect ratio suffices. There is no
uniform threshold for the mesh. Only the gain must be uniform.
-/
namespace Casimir.Slab
open Filter Topology Casimir.Secants Casimir.Limit
noncomputable section

def thin (q n : ℕ) := n - n / q

/-- At fixed scale n, the error made by pinning a symmetric slab in
place of a single plane is bounded by the initial secant slope. -/
theorem trim {D : ℕ → ℝ} (hD : ConvexFrom D 1)
    {C : ℝ} (hc : 0 < C) {n q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hu : drop D (thin q n) ≤ C) :
    (n : ℝ)^2 * (D (thin q n) - D n) ≤ 8*C / q := by
  let k := thin q n
  have hb : n / q * q ≤ n := Nat.div_mul_le_self n q
  have he : n ≤ 2*k := by
    have := Nat.mul_le_mul_left (n/q) hq
    unfold k thin
    omega
  have hk : 1 ≤ k := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hnR : (n : ℝ) ≤ 2*k := by exact_mod_cast he
  have hnK : (n : ℝ) - k = (n / q : ℕ) := by
    simp [k,thin,Nat.cast_sub (Nat.div_le_self n q)]
  have ha : ((n / q : ℕ) : ℝ)*q ≤ n := by exact_mod_cast hb
  have diff : D k - D n ≤ ((n : ℝ)-k)*(D k - D (k+1)) :=
    support hD hk (by omega)
  have hx : (k : ℝ)^3 * (D k - D (k+1)) ≤ C := hu
  have mul : (k : ℝ)^3 * (D k - D n) ≤ (n / q : ℕ)*C := by
    rw [hnK] at diff
    calc
      _ ≤ (k : ℝ)^3 * ((n / q : ℕ)*(D k - D (k+1))) :=
        mul_le_mul_of_nonneg_left diff (by positivity)
      _ = ((n / q : ℕ) : ℝ)*((k : ℝ)^3 * (D k - D (k+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  rw [le_div_iff₀ hqr]
  apply le_of_mul_le_mul_left _ (pow_pos hkR 3)
  change (k : ℝ)^3 * ((n : ℝ)^2 * (D k - D n) * q) ≤ _
  calc
    _ = (n : ℝ)^2 * ((k : ℝ)^3 * (D k - D n)) * q := by ring
    _ ≤ (n : ℝ)^2 * ((n / q : ℕ)*C) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mul (sq_nonneg _)) hqr.le
    _ = (n : ℝ)^2 * (((n / q : ℕ) : ℝ)*q) * C := by ring
    _ ≤ (n : ℝ)^2 * n * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) hc.le
    _ = (n : ℝ)^3 * C := by ring
    _ ≤ (2*(k : ℝ))^3 * C :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnR 3) hc.le
    _ = (k : ℝ)^3 * (8*C) := by ring

/-- The order of the quantifiers matters. First choose q, only then n. -/
theorem remove {D M : ℕ → ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hD : ConvexFrom D 1) (hu : ∀ᶠ n : ℕ in atTop, drop D n ≤ C)
    (hslab : ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      c ≤ (n : ℝ)^2 * (D (thin q n) - M (2*n))) :
    ∀ᶠ n : ℕ in atTop, c/2 ≤ (n : ℝ)^2 * (D n - M (2*n)) := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 hslab
  obtain ⟨T,hT⟩ := exists_nat_gt (16*C/c)
  let q := max 2 (max Q T)
  have hq : 2 ≤ q := le_max_left _ _
  have hq' : Q ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht : (T : ℝ) ≤ q :=
    by exact_mod_cast (show T ≤ q from le_trans (le_max_right _ _) (le_max_right _ _))
  have small : 8*C/(q : ℝ) ≤ c/2 := by
    have hpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [div_le_iff₀ hpos]
    linarith [(div_lt_iff₀ hc).mp (hT.trans_le ht)]
  obtain ⟨K,hK⟩ := eventually_atTop.1 hu
  filter_upwards [hQ q hq', eventually_ge_atTop (2*K+2)] with n hv hn
  have hk : K ≤ thin q n := by
    have := Nat.div_mul_le_self n q
    have := Nat.mul_le_mul_left (n/q) hq
    unfold thin
    omega
  have hr := trim hD hC hq (show 2 ≤ n by omega) (hK _ hk)
  linarith only [hv,hr,small]

/-- Passing the positive residual cost through the two quadratic limits. -/
theorem strict_ratio {plus minus : ℕ → ℝ} {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hp : Tendsto (scaled plus) atTop (𝓝 a))
    (hm : Tendsto (scaled minus) atTop (𝓝 b))
    (h : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^2 * (minus n - plus n - minus (2*n))) :
    3*b/4-a ≥ c ∧ 4/3 < b/a := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hb : b + 4*c ≤ 4 * (b - a) := by
    apply le_of_tendsto_of_tendsto ((hm.comp ht).add_const (4*c)) ((hm.sub hp).const_mul 4)
    filter_upwards [h] with n hn
    change scaled minus (2*n) + 4*c ≤ 4 * (scaled minus n - scaled plus n)
    simp only [scaled, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  constructor
  · linarith
  · rw [lt_div_iff₀ ha]
    linarith

end
end Casimir.Slab

