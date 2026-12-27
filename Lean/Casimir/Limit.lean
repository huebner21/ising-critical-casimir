import Casimir.Mesh
import Casimir.SecantsFilm

/-!
The assembly theorem. Geometric probability supplies the area estimates,
convexity and the comparison across every pair of sufficiently fine meshes.
The limiting amplitudes and the force limits are conclusions.
-/
namespace Casimir.Limit
open Filter Topology Casimir.Secants
noncomputable section

def scaled (x : ℕ → ℝ) (n : ℕ) := (n : ℝ)^2 * x n

def drop (x : ℕ → ℝ) (n : ℕ) := (n : ℝ)^3 * (x n - x (n+1))

structure Input (v : ℕ → ℝ) : Prop where
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ scaled v n
  upper : ∃ B : ℝ, ∀ᶠ n in atTop, scaled v n ≤ B
  mesh : ∃ C : ℝ, Mesh.Compare (scaled v) (scaled v) C

theorem residual {v : ℕ → ℝ} (h : Input v) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (scaled v) atTop (𝓝 a) := by
  obtain ⟨c,hc,hl⟩ := h.lower
  obtain ⟨B,hb⟩ := h.upper
  obtain ⟨C,hm⟩ := h.mesh
  have hx : ∀ᶠ n in atTop, 0 ≤ scaled v n ∧ scaled v n ≤ B :=
    (hl.and hb).mono fun _ hh ↦ ⟨hc.le.trans hh.1, hh.2⟩
  obtain ⟨a,ha⟩ := Mesh.convergence hm hx
  exact ⟨a,hc.trans_le (ge_of_tendsto ha hl),ha⟩

/-- Like-wall attraction, opposite-wall repulsion, and periodic attraction
are represented by positive magnitudes. The statement also proves the limit
for the difference in magnitudes. -/
theorem film_amplitudes {plus minus period : ℕ → ℝ} {N : ℕ}
    (hp : Input plus) (hm : Input minus) (ht : Input (fun k ↦ period (2*k)))
    (hcp : ConvexFrom plus N) (hcm : ConvexFrom minus N)
    (hct : ConvexFrom period N) (ho : AntitoneOn period {i | N ≤ i})
    (hcd : ConvexFrom (fun k ↦ minus k - plus k) N)
    (gap : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ scaled (fun i ↦ minus i - plus i) k) :
    ∃ a b p : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧
      Tendsto (scaled plus) atTop (𝓝 a) ∧ Tendsto (scaled minus) atTop (𝓝 b) ∧
      Tendsto (scaled period) atTop (𝓝 p) ∧
      Tendsto (drop plus) atTop (𝓝 (2*a)) ∧ Tendsto (drop minus) atTop (𝓝 (2*b)) ∧
      Tendsto (drop period) atTop (𝓝 (2*p)) ∧
      Tendsto (fun k ↦ drop minus k - drop plus k) atTop (𝓝 (2*(b-a))) := by
  obtain ⟨a,ha,pa⟩ := residual hp
  obtain ⟨b,_,mb⟩ := residual hm
  obtain ⟨q,hq,tq⟩ := residual ht
  obtain ⟨c,hc,hgap⟩ := gap
  obtain ⟨hab,hlim⟩ := strict_order hcd mb pa hc hgap
  have pt := even_to_all ho tq
  refine ⟨a,b,4*q,ha,hab,by positivity,pa,mb,pt,force_limit hcp pa,
    force_limit hcm mb,force_limit hct pt,?_⟩
  simpa only [drop,mul_sub] using hlim

end
end Casimir.Limit
