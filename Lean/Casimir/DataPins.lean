import Casimir.Data

/-!
# Monotone tests versus fixed assignments

Two finite conditional comparisons suffice. They follow from ferromagnetic
order in the application and are explicit assumptions here. The inequalities
are homogeneous in the two test functions, so the receiving means need not
equal one.
-/
noncomputable section
namespace Casimir.Data
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Joint moment under a density relative to the product. -/
def mixed (p : X → ℝ) (q : Y → ℝ) (r : X → Y → ℝ)
    (f : X → ℝ) (g : Y → ℝ) :=
  ∑ z : X × Y, (prod p q z * r z.1 z.2) * prod f g z

/-- Conditional expectation of the first test at the second endpoint. -/
def firstGiven (p : X → ℝ) (r : X → Y → ℝ) (f : X → ℝ) (y : Y) :=
  ∑ x, p x * f x * r x y

theorem mixed_eq (p : X → ℝ) (q : Y → ℝ) (r : X → Y → ℝ)
    (f : X → ℝ) (g : Y → ℝ) :
    mixed p q r f g = ∑ y, firstGiven p r f y * (q y * g y) := by
  unfold mixed firstGiven
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  unfold prod
  ring

/-- Same signs. The two stochastic comparisons specialize to the maximizers
a and b in the spin application. -/
theorem like_pins (p : X → ℝ) (q : Y → ℝ) (r : X → Y → ℝ)
    (f : X → ℝ) (g : Y → ℝ) (a : X) (b : Y)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hcond : ∀ y, firstGiven p r f y ≤ firstGiven p r f b)
    (hpin : ∀ x, r x b ≤ r a b) :
    mixed p q r f g ≤ (∑ x, p x * f x) * r a b * ∑ y, q y * g y := by
  rw [mixed_eq, mul_sum]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hq y) (hg y))
  refine (hcond y).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hpin x) (mul_nonneg (hp x) (hf x))

/-- Opposite signs. Minimize the first test at the opposite pin and then
minimize its likelihood ratio at the like pin. -/
theorem opposite_pins (p : X → ℝ) (q : Y → ℝ) (r : X → Y → ℝ)
    (f : X → ℝ) (g : Y → ℝ) (a : X) (b : Y)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hcond : ∀ y, firstGiven p r f b ≤ firstGiven p r f y)
    (hpin : ∀ x, r a b ≤ r x b) :
    (∑ x, p x * f x) * r a b * (∑ y, q y * g y) ≤ mixed p q r f g := by
  rw [mixed_eq, mul_sum]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hq y) (hg y))
  refine le_trans ?_ (hcond y)
  rw [sum_mul]
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hpin x) (mul_nonneg (hp x) (hf x))

end Casimir.Data
