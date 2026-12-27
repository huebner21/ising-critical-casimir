import Casimir.Wall

/-!
# Comparing a terminal weight with a shifted terminal

The vectors are scaled so that their pairing with the positive reference
vector is one. For the Ising application this reference is the Perron
vector and T is divided by its Perron root. Association is needed only
under the shifted terminal, never under an arbitrary positive tilt.
-/

noncomputable section
namespace Casimir.Wall
open Finset

variable {X : Type*} [Fintype X]

theorem weighted (M : Matrix X X ℝ) (L R ψ : X → ℝ) (hp : ∀ i, 0 < ψ i) :
    ∑ i, ψ i * L i * (stepR M R i / ψ i) = Z M L R := by
  apply sum_congr rfl
  intro i _
  rw [mul_comm (ψ i), mul_assoc, mul_div_cancel₀ _ (hp i).ne']
  unfold stepR
  rw [mul_sum]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem swap (M : Matrix X X ℝ) (L R : X → ℝ) :
    Z M L R = Z M.transpose R L := by
  unfold Z
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Matrix.transpose_apply]
  ring

theorem shift_four [DecidableEq X] (T : Matrix X X ℝ) (L R : X → ℝ) (d : ℕ) :
    Z (T^d) (stepL T (stepL T L)) (stepR T (stepR T R)) =
      Z (T^(d+4)) L R := by
  rw [both_steps, both_steps]

variable [Preorder X]

/-- FKG on a single layer with probability weight p. -/
def FKG (p : X → ℝ) : Prop :=
  ∀ (f g : X → ℝ), Monotone f → Monotone g →
    (∑ i, p i * f i) * (∑ i, p i * g i) ≤ ∑ i, p i * (f i * g i)

/-- Sign-adjusted order allows a single statement for either pin. -/
structure Tilt (ψ A L : X → ℝ) (s : ℝ) : Prop where
  positive : ∀ i, 0 < A i
  normalized : ∑ i, ψ i * L i = 1
  associated : FKG (fun i => ψ i * A i)
  order : Monotone fun i => s * (L i / A i)

theorem tilt_comparison (M : Matrix X X ℝ) (ψ A L R : X → ℝ) {s t : ℝ}
    (hp : ∀ i, 0 < ψ i) (h : Tilt ψ A L s)
    (hg : Monotone fun i => t * (stepR M R i / ψ i)) :
    s*t * Z M A R ≤ s*t * Z M L R := by
  have hh := h.associated _ _ h.order hg
  have hs : ∑ i, ψ i * A i * (s * (L i / A i)) = s := by
    calc
      _ = s * ∑ i, ψ i * L i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        have := h.positive i
        field_simp
      _ = _ := by rw [h.normalized, mul_one]
  have ht : ∑ i, ψ i * A i * (t * (stepR M R i / ψ i)) = t * Z M A R := by
    rw [← weighted M A R ψ hp, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr : ∑ i, ψ i * A i * (s * (L i / A i) * (t * (stepR M R i / ψ i))) =
      s*t * Z M L R := by
    rw [← weighted M L R ψ hp, mul_sum]
    apply sum_congr rfl
    intro i _
    have := h.positive i
    field_simp
  rw [hs, ht, hr, ← mul_assoc] at hh
  exact hh

/-- Two replacements. With signs +1 and −1 this reverses the inequality
for opposite terminals, as required before taking the signed logarithm. -/
theorem shifted_bound [DecidableEq X] (T : Matrix X X ℝ) (ψ A B L R : X → ℝ)
    (d : ℕ) {s t : ℝ} (hp : ∀ i, 0 < ψ i)
    (hl : Tilt ψ (stepL T (stepL T A)) L s)
    (hr : Tilt ψ (stepR T (stepR T B)) R t)
    (hfirst : Monotone fun i => t * (stepR (T^d) (stepR T (stepR T B)) i / ψ i))
    (hsecond : Monotone fun i => s * (stepR (T^d).transpose L i / ψ i)) :
    s*t * Z (T^(d+4)) A B ≤ s*t * Z (T^d) L R := by
  rw [← shift_four]
  refine (tilt_comparison _ _ _ _ _ hp hl hfirst).trans ?_
  rw [swap, swap (T^d) L R, mul_comm s]
  exact tilt_comparison _ _ _ _ _ hp hr hsecond

end Casimir.Wall
