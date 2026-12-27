import Casimir.Screen
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Rare assignments in a finite patch reveal

At fixed readings and earlier pins, let w(u,i) be the joint weight of patch
configuration u and end assignment i. The reference mass p(i) at the end
can be arbitrarily small. The bounds below are independent of that mass
and of the sizes of both lattices. The input is the FKG lattice condition
for positive weights. Marginalization uses the four functions theorem.
-/
noncomputable section
namespace Casimir.Screen
open Finset

variable {X U I : Type*}

/-- Strictly positive log-supermodular weights, before normalization. -/
structure LatticeWeight [Lattice X] (w : X → ℝ) : Prop where
  pos : ∀ a, 0 < w a
  lattice : ∀ a b, w a * w b ≤ w (a ⊓ b) * w (a ⊔ b)

/-- Summing over any hidden finite spin lattice preserves the lattice condition. -/
theorem LatticeWeight.marginal [Lattice X] [DistribLattice I] [Fintype I] [Nonempty I]
    {w : X × I → ℝ} (hw : LatticeWeight w) :
    LatticeWeight (fun x => ∑ i, w (x,i)) := by
  constructor
  · intro x
    exact sum_pos (fun _ _ => hw.pos _) univ_nonempty
  · intro x y
    have hn (z : X) : 0 ≤ (fun i => w (z,i)) := fun i => (hw.pos _).le
    exact four_functions_theorem_univ _ _ _ _ (hn x) (hn y) (hn (x ⊓ y)) (hn (x ⊔ y))
      (fun i j => hw.lattice (x,i) (y,j))

/-- The earlier pins are associated even for signed increasing tests.
Shift both tests by their respective minima before applying FKG. -/
theorem LatticeWeight.associated [DistribLattice X] [OrderBot X] [Fintype X]
    {w : X → ℝ} (hw : LatticeWeight w) (h1 : ∑ x, w x = 1) : Associated w := by
  intro f g hf hg
  have hav (a : X → ℝ) (c : ℝ) :
      avg w (fun x => a x - c) = avg w a - c := by
    simp only [avg, mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  have h := fkg (fun x => f x - f ⊥) (fun x => g x - g ⊥) w
    (fun x => (hw.pos x).le) (fun x => sub_nonneg.mpr (hf bot_le))
    (fun x => sub_nonneg.mpr (hg bot_le))
    (fun _ _ h => sub_le_sub (hf h) le_rfl)
    (fun _ _ h => sub_le_sub (hg h) le_rfl) hw.lattice
  rw [h1, one_mul] at h
  change avg w (fun x => f x - f ⊥) * avg w (fun x => g x - g ⊥) ≤
    avg w (fun x => (f x - f ⊥) * (g x - g ⊥)) at h
  rw [hav, hav] at h
  have ht : avg w (fun x => (f x - f ⊥) * (g x - g ⊥)) =
      pair w f g - avg w f * g ⊥ - avg w g * f ⊥ + f ⊥ * g ⊥ := by
    rw [← one_mul (f ⊥ * g ⊥), ← h1]
    simp only [pair, avg, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [ht] at h
  linarith

section Odds
variable [Lattice U] [Lattice I] [Fintype I] [BoundedOrder I]
    {w : U × I → ℝ} {p : I → ℝ}

/-- Posterior mean of a single end indicator divided by its prior mass. -/
def pin (w : U × I → ℝ) (p : I → ℝ) (i : I) (u : U) : ℝ :=
  (w (u,i) / (∑ j, w (u,j))) / p i

theorem pin_pos (hw : LatticeWeight w) (hp : ∀ i, 0 < p i) (i : I) (u : U) :
    0 < pin w p i u :=
  div_pos (div_pos (hw.pos _) (sum_pos (fun _ _ => hw.pos _) univ_nonempty)) (hp i)

omit [Fintype I] [BoundedOrder I] in
theorem pin_cross (hw : LatticeWeight w) {u v : U} {i j : I}
    (hu : u ≤ v) (hi : i ≤ j) :
    w (v,i) * w (u,j) ≤ w (u,i) * w (v,j) := by
  have h := hw.lattice (v,i) (u,j)
  change _ ≤ w (v ⊓ u,i ⊓ j) * w (v ⊔ u,i ⊔ j) at h
  rwa [inf_eq_right.mpr hu, inf_eq_left.mpr hi, sup_eq_left.mpr hu, sup_eq_right.mpr hi] at h

/-- Bayes normalization divides both sides by the same positive factors. -/
theorem pin_order (hw : LatticeWeight w) (hp : ∀ i, 0 < p i) {u v : U} {i j : I}
    (hu : u ≤ v) (hi : i ≤ j) :
    pin w p i v * pin w p j u ≤ pin w p i u * pin w p j v := by
  have hd (x : U) : 0 < ∑ k, w (x,k) := sum_pos (fun _ _ => hw.pos _) univ_nonempty
  unfold pin
  rw [div_mul_div_comm, div_mul_div_comm _ _ (w (v,j) / _) (p j)]
  apply div_le_div_of_nonneg_right _ (mul_pos (hp i) (hp j)).le
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (∑ k, w (v,k)) (∑ k, w (u,k))]
  exact div_le_div_of_nonneg_right (pin_cross hw hu hi) (mul_pos (hd u) (hd v)).le

/-- The patch odds for any assignment lie between the two extreme odds. -/
theorem odds_sandwich (hw : LatticeWeight w) (hp : ∀ i, 0 < p i)
    (i : I) {u v : U} (hu : u ≤ v) :
    pin w p ⊥ v / pin w p ⊥ u ≤ pin w p i v / pin w p i u ∧
    pin w p i v / pin w p i u ≤ pin w p ⊤ v / pin w p ⊤ u := by
  constructor
  · rw [div_le_div_iff₀ (pin_pos hw hp _ _) (pin_pos hw hp _ _), mul_comm (pin w p i v)]
    exact pin_order hw hp hu bot_le
  · rw [div_le_div_iff₀ (pin_pos hw hp _ _) (pin_pos hw hp _ _), mul_comm (pin w p ⊤ v)]
    exact pin_order hw hp hu le_top

/-- Summing the crossed inequalities over the other end assignments gives
monotonicity of the two extreme conditional means. -/
theorem pin_extremes (hw : LatticeWeight w) (hp : ∀ i, 0 < p i) :
    Monotone (pin w p ⊤) ∧ Antitone (pin w p ⊥) := by
  have hd (x : U) : 0 < ∑ k, w (x,k) := sum_pos (fun _ _ => hw.pos _) univ_nonempty
  constructor
  · intro u v hu
    apply div_le_div_of_nonneg_right _ (hp ⊤).le
    rw [div_le_div_iff₀ (hd u) (hd v), mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm (w (u,⊤)), mul_comm (w (v,⊤))]
    exact pin_cross hw hu le_top
  · intro u v hu
    apply div_le_div_of_nonneg_right _ (hp ⊥).le
    rw [div_le_div_iff₀ (hd v) (hd u), mul_sum, mul_sum]
    exact sum_le_sum fun _ _ => pin_cross hw hu bot_le

variable [BoundedOrder U] {B : ℝ}

/-- The sum of the ranges of the plus and minus end responses. -/
def extremeSpread (w : U × I → ℝ) (p : I → ℝ) : ℝ :=
  (pin w p ⊤ ⊤ - pin w p ⊤ ⊥) + (pin w p ⊥ ⊥ - pin w p ⊥ ⊤)

/-- Compare two possibly incomparable patches through the bottom patch.
Only the upward leg needs the plus range and only the downward leg needs
the minus range, saving a factor two over a symmetric triangle bound. -/
theorem pin_oscillation (hw : LatticeWeight w) (hp : ∀ i, 0 < p i)
    (hB : 0 ≤ B) (hsep : ∀ i u, 1 ≤ B * pin w p i u ∧ pin w p i u ≤ B)
    (i : I) (u v : U) :
    |pin w p i v - pin w p i u| ≤ B ^ 2 * extremeSpread w p := by
  obtain ⟨hg, hh⟩ := pin_extremes hw hp
  have bound (s t : U) : pin w p i t - pin w p i s ≤ B ^ 2 * extremeSpread w p := by
    have hg' := ratio_increment hB (hsep i ⊥).2 (hsep ⊤ ⊥).1
      (hg (bot_le : ⊥ ≤ t)) (pin_order hw hp bot_le le_top)
    have hh' := ratio_increment hB (hsep i s).2 (hsep ⊥ s).1
      (hh (bot_le : ⊥ ≤ s)) (by
        rw [mul_comm (pin w p i ⊥), mul_comm (pin w p i s)]
        exact pin_order hw hp bot_le bot_le)
    calc
      _ = pin w p i t - pin w p i ⊥ + (pin w p i ⊥ - pin w p i s) := by ring
      _ ≤ _ := add_le_add hg' hh'
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub (hg le_top) le_rfl)
          (sub_le_sub le_rfl (hh le_top))) (sq_nonneg _)
  exact abs_sub_le_iff.mpr ⟨bound u v, bound v u⟩

end Odds

/-- An oscillation bound controls the increment from the old conditional
mean, for any distribution of the new patch given the preceding reveals. -/
theorem increment_of_range [Fintype U] {a f : U → ℝ} {D : ℝ}
    (ha : ∀ u, 0 ≤ a u) (h1 : ∑ u, a u = 1)
    (h : ∀ u v, |f v - f u| ≤ D) (v : U) : |f v - avg a f| ≤ D := by
  have he : f v - avg a f = ∑ u, a u * (f v - f u) := by
    simp only [avg, mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ u, a u * D := by
      apply sum_le_sum
      intro u _
      rw [abs_mul, abs_of_nonneg (ha u)]
      exact mul_le_mul_of_nonneg_left (h u v) (ha u)
    _ = D := by rw [← sum_mul, h1, one_mul]

section Reveal

variable [DistribLattice X] [OrderBot X] [Fintype X]
    [DistribLattice U] [BoundedOrder U] [Fintype U]
    [DistribLattice I] [BoundedOrder I] [Fintype I]

/-- Joint weights after summing out the end assignment. -/
def patchMass (w : (X × U) × I → ℝ) (z : X × U) := ∑ i, w (z,i)

/-- Distribution of the earlier reveals. -/
def earlier (w : (X × U) × I → ℝ) (x : X) := ∑ u, patchMass w (x,u)

/-- Distribution of the current patch given the earlier reveals. -/
def nextPatch (w : (X × U) × I → ℝ) (x : X) (u : U) :=
  patchMass w (x,u) / earlier w x

/-- End response at a given realization of both reveals. -/
def response (w : (X × U) × I → ℝ) (p : I → ℝ) (i : I) (x : X) (u : U) :=
  pin (fun z : U × I => w ((x,z.1),z.2)) p i u

/-- Relative covariance estimates for the two patch events. These are
before conditioning on earlier spins. The signed test is increasing. -/
def RelativeEnds (w : (X × U) × I → ℝ) (F : X → U → ℝ) (e B M : ℝ) : Prop :=
  ∀ u ∈ ({⊤, ⊥} : Set U),
    |pair (earlier w) (fun x => F x u) (fun x => nextPatch w x u) -
      avg (earlier w) (fun x => nextPatch w x u) * M| ≤
      e * avg (earlier w) (fun x => nextPatch w x u) * B

variable {w : (X × U) × I → ℝ} {p : I → ℝ} {e B M N : ℝ}

/-- Integrate over the earlier pins and the new patch. Both the conditional
orders and association follow from the one joint lattice inequality. -/
theorem rare_increment (hw : LatticeWeight w) (h1 : ∑ x, earlier w x = 1)
    (hp : ∀ i, 0 < p i) (hB : 0 ≤ B)
    (hsep : ∀ i x u, 1 ≤ B * response w p i x u ∧ response w p i x u ≤ B)
    (hplus : RelativeEnds w (response w p ⊤) e B M)
    (hminus : RelativeEnds w (fun x u => -response w p ⊥ x u) e B N)
    (i : I) :
    avg (earlier w) (fun x => avg (nextPatch w x) (fun u =>
      |response w p i x u - avg (nextPatch w x) (response w p i x)|)) ≤
      4 * B ^ 3 * e := by
  have ha : LatticeWeight (patchMass w) := hw.marginal
  have hq : LatticeWeight (earlier w) := ha.marginal
  have hr (x : X) (u : U) : 0 < nextPatch w x u := div_pos (ha.pos _) (hq.pos x)
  have hr1 (x : X) : ∑ u, nextPatch w x u = 1 := by
    unfold nextPatch
    rw [← sum_div]
    exact div_self (hq.pos x).ne'
  have hex (u : U) : 0 < avg (earlier w) (fun x => nextPatch w x u) :=
    sum_pos (fun x _ => mul_pos (hq.pos x) (hr x u)) univ_nonempty
  have ht : Monotone (fun x => nextPatch w x ⊤) ∧ Antitone (fun x => nextPatch w x ⊥) := by
    simpa only [Monotone, Antitone, pin, div_one, nextPatch, earlier] using
      pin_extremes ha (p := fun _ => 1) (fun _ => one_pos)
  have hs (u : U) : LatticeWeight (fun z : X × I => w ((z.1,u),z.2)) := by
    refine ⟨fun _ => hw.pos _, ?_⟩
    intro a b
    have h := hw.lattice ((a.1,u),a.2) ((b.1,u),b.2)
    change _ ≤ w ((a.1 ⊓ b.1,u ⊓ u),a.2 ⊓ b.2) * w ((a.1 ⊔ b.1,u ⊔ u),a.2 ⊔ b.2) at h
    rw [inf_idem, sup_idem] at h
    exact h
  have hg (u : U) : Monotone (fun x => response w p ⊤ x u) :=
    (pin_extremes (hs u) hp).1
  have hh (u : U) : Monotone (fun x => -response w p ⊥ x u) :=
    (pin_extremes (hs u) hp).2.neg
  have hG := screened_range (hq.associated h1) ht.1 ht.2 (hg ⊤) (hg ⊥)
    (hex ⊤) (hex ⊥) (hplus ⊤ (by simp)) (hplus ⊥ (by simp))
  have hH := screened_range (hq.associated h1) ht.1 ht.2 (hh ⊤) (hh ⊥)
    (hex ⊤) (hex ⊥) (hminus ⊤ (by simp)) (hminus ⊥ (by simp))
  let D := fun x => (response w p ⊤ x ⊤ - response w p ⊤ x ⊥) +
    (-response w p ⊥ x ⊤ - -response w p ⊥ x ⊥)
  have hD : avg (earlier w) D ≤ 2 * e * B + 2 * e * B := by
    unfold avg D
    simp only [mul_add, sum_add_distrib]
    exact add_le_add hG hH
  calc
    _ ≤ avg (earlier w) (fun x => B ^ 2 * D x) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hq.pos x).le
      have hs' : LatticeWeight (fun z : U × I => w ((x,z.1),z.2)) := by
        refine ⟨fun _ => hw.pos _, ?_⟩
        intro a b
        have h := hw.lattice ((x,a.1),a.2) ((x,b.1),b.2)
        change _ ≤ w ((x ⊓ x,a.1 ⊓ b.1),a.2 ⊓ b.2) * w ((x ⊔ x,a.1 ⊔ b.1),a.2 ⊔ b.2) at h
        rw [inf_idem, sup_idem] at h
        exact h
      have hd : D x = extremeSpread (fun z : U × I => w ((x,z.1),z.2)) p := by
        unfold D response extremeSpread
        ring
      have hinc (u : U) : |response w p i x u - avg (nextPatch w x) (response w p i x)| ≤
          B ^ 2 * D x := by
        rw [hd]
        exact increment_of_range (fun v => (hr x v).le) (hr1 x)
          (pin_oscillation hs' hp hB (fun j v => hsep j x v) i) u
      apply (sum_le_sum (s := univ) (fun u _ =>
        mul_le_mul_of_nonneg_left (hinc u) (hr x u).le)).trans
      rw [← sum_mul, hr1 x, one_mul]
    _ = B ^ 2 * avg (earlier w) D := by
      rw [avg, avg, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ B ^ 2 * (2 * e * B + 2 * e * B) := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    _ = _ := by ring

end Reveal

/-- Sum the rare-label increment bounds over the collar. The successive
reveals may have different patch spaces. Only their averaged bounds enter.
Use conditional independence at the last reveal to identify J. -/
theorem rare_collar [Fintype X] {p : X → ℝ} (m : ℕ) {B M N J : ℝ}
    (f g : ℕ → X → ℝ) (e : ℕ → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hB : 0 ≤ B)
    (h0 : pair p (f 0) (g 0) = M * N) (hm : pair p (f m) (g m) = J)
    (hf : ∀ i < m, pair p (f (i+1)) (g i) = pair p (f i) (g i))
    (hg : ∀ i < m, pair p (f i) (g (i+1)) = pair p (f i) (g i))
    (hC : ∀ i < m, ∀ x, |g (i+1) x - g i x| ≤ 2 * B)
    (hav : ∀ i < m, avg p (fun x => |f (i+1) x - f i x|) ≤ 4 * B ^ 3 * e i) :
    |J - M * N| ≤ 8 * B ^ 4 * ∑ i ∈ range m, e i := by
  let R := fun i x => |f (i+1) x - f i x|
  have hR (i) (hi : i < m) : avg p (R i) ≤ 2 * (2 * B ^ 2 * e i) * B :=
    (hav i hi).trans_eq (by ring)
  have h := collar (B := B) m f g (fun i => 2 * B ^ 2 * e i) R
    hp hB h0 hm hf hg (fun _ _ _ => le_rfl) hC hR
  rw [← mul_sum] at h
  exact h.trans_eq (by ring)

end Casimir.Screen
