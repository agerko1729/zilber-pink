import ZilberPink.ScalarFactor
import ZilberPink.BBTSublevelCoordinate
import ZilberPink.RestrictedLevelArithmetic

/-!
# A closed period embedding at connected principal level four
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

variable (W : WeightedVariation (F.base v).M 1) (z : (F.base v).X)

theorem exists_identity_factor (hv : Injective v)
    (hm : ∀ i, Nonempty (W.MarkedProjection (F.parameter v i).weighted))
    (hg : W.V.monodromyGroup z ≤ W.V.connectedPrincipalGroup (F.base v).smooth z 4) :
    ∃ H : W.V.AlgebraicPeriodFactor (F.base v).smooth hg (F.base v).M, H.f = id := by
  let s := (F.base v).smooth
  let Γ := W.V.connectedPrincipalGroup s z 4
  have hd := W.V.arithmeticLevel_connectedPrincipal s z 4
  have hi := (W.V.connectedPrincipalGroup_le_identity s z 4).trans (W.V.integralIdentityGroup_le_domain s z)
  have he (i) : ∃ G : DomainQuotient Γ (W.V.hodgeDomain z) → ℂ, Continuous G ∧
      (∀ u, DomainQuotient.Holomorphic univ u G) ∧
      ∀ x, G (W.V.hodgePeriodMap hg s ((F.base v).M.point x)) = F.values v ((F.base v).M.point x) i := by
    obtain ⟨P⟩ := hm i
    exact (F.parameter v i).exists_sublevel_coordinate P s z hg (hi.trans le_sup_right) hd.1
  choose G hc ha he using he
  let R : Reader W.V hg := ⟨G,hc,ha,he⟩
  exact R.factor hv hd.domain

end ScalarChart
end
end ZilberPink.Coordinates
