import Casimir.PinOdds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum

/-!
The finite ferromagnetic Ising weight on an arbitrary list of bonds,
with real site fields, satisfies the lattice condition. Spins can be
grouped into blocks, pinned, and marginalized. The Gaussian likelihood
updates the fields, up to a constant independent of all spins.
-/
noncomputable section
namespace Casimir.Spin
open Casimir.Screen Finset Real

def sign : Bool → ℝ
  | false => -1
  | true => 1

theorem single (a b : Bool) : sign a + sign b = sign (a ⊓ b) + sign (a ⊔ b) := by
  cases a <;> cases b <;> norm_num [sign]

theorem bond (a b c d : Bool) :
    sign a * sign b + sign c * sign d ≤
    sign (a ⊓ c) * sign (b ⊓ d) + sign (a ⊔ c) * sign (b ⊔ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [sign]

variable {V E X : Type*} [Fintype V] [Fintype E]
    (l r : E → V) (J : E → ℝ) (h : V → ℝ)

def exponent (x : V → Bool) : ℝ :=
  (∑ e, J e * (sign (x (l e)) * sign (x (r e)))) + ∑ v, h v * sign (x v)

/-- Put each bond once in E. Nonuniform ferromagnetic couplings and
arbitrary fields are allowed. -/
theorem gibbs (hJ : ∀ e, 0 ≤ J e) :
    LatticeWeight (fun x => exp (exponent l r J h x)) := by
  refine ⟨fun _ => exp_pos _, ?_⟩
  intro x y
  rw [← exp_add, ← exp_add, exp_le_exp]
  unfold exponent
  rw [add_add_add_comm, add_add_add_comm _ _ (∑ e, J e *
    (sign ((x ⊔ y) (l e)) * sign ((x ⊔ y) (r e)))),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro e _
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (bond _ _ _ _) (hJ e)
  · apply sum_le_sum
    intro v _
    rw [← mul_add, ← mul_add]
    exact le_of_eq (congrArg (fun z => h v * z) (single _ _))

/-- The logarithm of the likelihood relative to standard Gaussian noise
has a spin-independent quadratic term. -/
theorem gaussian_update (s y : V → ℝ) (x : V → Bool) :
    exponent l r J h x + (∑ v, (y v * (s v * sign (x v)) - (s v * sign (x v))^2/2)) =
    exponent l r J (fun v => h v + y v * s v) x - ∑ v, (s v)^2/2 := by
  unfold exponent
  rw [add_assoc, add_sub_assoc, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  cases hx : x v <;> simp only [sign] <;> ring

/-- An assembly map can collect spin blocks and insert fixed spins.
The positive constant includes any normalization factor. -/
theorem grouped [Lattice X] (assemble : X → V → Bool)
    (hi : ∀ a b, assemble (a ⊓ b) = assemble a ⊓ assemble b)
    (hs : ∀ a b, assemble (a ⊔ b) = assemble a ⊔ assemble b)
    (hJ : ∀ e, 0 ≤ J e) {c : ℝ} (hc : 0 < c) :
    LatticeWeight (fun x => c * exp (exponent l r J h (assemble x))) := by
  refine ⟨fun _ => mul_pos hc (exp_pos _), ?_⟩
  intro a b
  rw [hi, hs, mul_mul_mul_comm, mul_mul_mul_comm c _ c]
  exact mul_le_mul_of_nonneg_left ((gibbs l r J h hJ).lattice _ _) (mul_self_nonneg _)

/-- Finite closed inequalities pass to positive limiting marginal
probabilities. The thermodynamic convergence is an explicit input. -/
theorem pass_to_limit [Lattice X] (w : ℕ → X → ℝ) (p : X → ℝ)
    (hw : ∀ n, LatticeWeight (w n)) (hp : ∀ x, 0 < p x)
    (hlim : ∀ x, Filter.Tendsto (fun n => w n x) Filter.atTop (nhds (p x))) :
    LatticeWeight p := by
  refine ⟨hp, ?_⟩
  intro x y
  exact le_of_tendsto_of_tendsto ((hlim x).mul (hlim y))
    ((hlim (x ⊓ y)).mul (hlim (x ⊔ y))) (Filter.Eventually.of_forall fun n => (hw n).lattice x y)

end Casimir.Spin
