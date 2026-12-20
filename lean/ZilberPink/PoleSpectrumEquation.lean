import ZilberPink.PoleSpectrumTable
import ZilberPink.SpectrumCoverIrreducible

/-!
# A finite collection of rational formulas on each configuration space

A pattern distinguishes the original punctures among the sites. The
indices in a pattern specify every coefficient of the numerator. No
comparison frame or filtration is needed to decode the equation.
-/

namespace ZilberPink.ScottMotion.RealSites.PoleData

open Set Function Coordinates Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneFlag PathCover
noncomputable section

variable {n r : ℕ}

abbrev Pattern (n r : ℕ) :=
  Finset (Fin n) × (Fin r → Fin r → Fin n → Label → Fin n)

namespace Pattern
variable (p : Pattern n r)

def sites (x : Vec n) : Finset ℂ := p.1.image x

def coefficient (x : Vec n) (i j : Fin r) (k : Fin n) : ℂ := value (x ∘ p.2 i j k)

def system (x : Vec n) (z : ℂ) : Mat r := fun i j =>
  (poles (p.sites x) z)⁻¹ * ∑ k : Fin n, p.coefficient x i j k * z^k.val

theorem sites_act (x : Vec n) (σ : ArithmeticAut) : p.sites (σ ∘ x) = (p.sites x).image σ :=
  Finset.image_image.symm

theorem coefficient_act (x : Vec n) (σ : ArithmeticAut) (i j : Fin r) (k : Fin n) :
    p.coefficient (σ ∘ x) i j k = σ (p.coefficient x i j k) :=
  value_act _ _

theorem system_act (x : Vec n) (σ : ArithmeticAut) : p.system (σ ∘ x) = conjugate σ (p.system x) := by
  funext z
  obtain ⟨t,rfl⟩ := σ.surjective z
  rw [conjugate_apply]
  ext i j
  change p.system (σ ∘ x) (σ t) i j = σ (p.system x t i j)
  simp only [system,sites_act,poles_image,coefficient_act,map_mul,map_inv₀,map_sum,map_pow]

theorem integral_of_conjugate (x : Vec n) (σ : ArithmeticAut)
    (hx : IntegralSpectra (p.sites x) (p.system x)) :
    IntegralSpectra (p.sites (σ ∘ x)) (p.system (σ ∘ x)) := by
  intro τ
  have ht := hx (σ.trans τ)
  rw [←sites_act,←system_act] at ht ⊢
  exact ht

theorem integral_iff {x y : Vec n} (h : parameterClosure x = parameterClosure y) :
    IntegralSpectra (p.sites x) (p.system x) ↔ IntegralSpectra (p.sites y) (p.system y) := by
  have hx : Specialization.Specializes x y := mem_parameterClosure.mp (h.symm ▸ (show y ∈ parameterClosure y from fun _ _ he => he))
  have hy : Specialization.Specializes y x := mem_parameterClosure.mp (h ▸ (show x ∈ parameterClosure x from fun _ _ he => he))
  obtain ⟨σ,hσ⟩ := Specialization.exists_arithmeticAut hx hy
  obtain ⟨τ,hτ⟩ := Specialization.exists_arithmeticAut hy hx
  exact ⟨fun hv => hσ ▸ p.integral_of_conjugate x σ hv,fun hv => hτ ▸ p.integral_of_conjugate y τ hv⟩

end Pattern

end
end ZilberPink.ScottMotion.RealSites.PoleData
