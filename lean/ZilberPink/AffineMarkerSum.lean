import ZilberPink.AffineMarkerFactor
import ZilberPink.BBTModularCoordinate
import ZilberPink.ArithmeticFiniteness

/-!
# A closed period embedding containing any prescribed weight-one summand
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

variable (hp : p ≠ 0) (W : WeightedVariation (base p hp).M 1)

def family : List (WeightedVariation (base p hp).M 1) :=
  W :: (Finset.univ.toList.map fun a : Index d => (parameter p hp a).weighted)

def enlarged := WeightedVariation.sum (family p hp W)

theorem exists_identity_factor (z : (base p hp).X) :
    let V := (enlarged p hp W).V
    let Γ := V.monodromyGroup z ⊔ V.integralDomainGroup (base p hp).smooth z
    V.ArithmeticLevel (base p hp).smooth z Γ ∧
      ∃ F : V.AlgebraicPeriodFactor (base p hp).smooth (Γ := Γ) (z := z) le_sup_left (base p hp).M, F.f = id := by
  let V := (enlarged p hp W).V
  let s := (base p hp).smooth
  let Γ := V.monodromyGroup z ⊔ V.integralDomainGroup s z
  have hΓ : V.monodromyGroup z ≤ Γ := le_sup_left
  have hl : V.ArithmeticLevel s z Γ :=
    ⟨V.preservesDomain_sup_integralDomainGroup s z,V.integralDomainGroup_commensurable_sup s z⟩
  have hm (a) : (parameter p hp a).weighted ∈ family p hp W :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,by simp,rfl⟩)
  have he (a) : ∃ G : DomainQuotient Γ (V.hodgeDomain z) → ℂ, Continuous G ∧
      (∀ u, DomainQuotient.Holomorphic univ u G) ∧
      ∀ x, G (V.hodgePeriodMap hΓ s ((base p hp).M.point x)) = values p (back (cut p) x) a :=
    (parameter p hp a).exists_modular_coordinate (hm a) s z
  choose G hc ha hv using he
  let R : Reader V hΓ := ⟨G,hc,ha,hv⟩
  exact ⟨hl,R.factor hl.domain⟩

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
