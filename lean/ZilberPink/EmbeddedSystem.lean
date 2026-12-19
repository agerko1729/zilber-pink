import ZilberPink.MaximalPointDrops
import ZilberPink.EmbeddedPointBound

/-!
# The maximal atypical singletons of a closed period embedding
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal

/-- Weight one on a principal affine open, embedded by its periods.
The arithmetic level is fixed by the system and the reference point. -/
structure EmbeddedSystem where
  d : ℕ
  p : PrimeChart.Pol d
  hp : p ≠ 0
  W : WeightedVariation (obj p hp).M 1
  z : (obj p hp).X
  factor : W.V.AlgebraicPeriodFactor (obj p hp).smooth
    (Γ := W.V.monodromyGroup z ⊔ W.V.integralDomainGroup (obj p hp).smooth z)
    (z := z) le_sup_left (obj p hp).M
  identity : factor.f = id

namespace EmbeddedSystem

variable (E : EmbeddedSystem)

abbrev B := obj E.p E.hp
abbrev V := E.W.V
abbrev level := E.V.monodromyGroup E.z ⊔ E.V.integralDomainGroup E.B.smooth E.z

theorem arithmetic : E.V.ArithmeticLevel E.B.smooth E.z E.level :=
  ⟨E.V.preservesDomain_sup_integralDomainGroup E.B.smooth E.z,
    E.V.integralDomainGroup_commensurable_sup E.B.smooth E.z⟩

theorem period (Y : Subvariety E.B.X) : E.V.data.p Y = sdim Y :=
  E.factor.period_of_identity E.arithmetic.domain E.identity Y

def maximalPoints : Set E.B.X :=
  {x | point x ∈ maximalMembers
    (E.V.atypicalBySheaf E.B.smooth (Γ := E.level) (z := E.z) le_sup_left E.arithmetic.domain)}

theorem maximalPoints_eq : E.maximalPoints = E.V.maximalPointDrops := by
  have hd : DenseRange E.factor.f := by rw [E.identity]; exact surjective_id.denseRange
  unfold maximalPoints
  rw [E.V.atypicalBySheaf_eq,E.factor.atypical_of_smooth_target E.arithmetic.domain hd]
  exact Set.ext fun x => (E.V.maximalPointDrops_iff E.period x).symm

end EmbeddedSystem
end
end ZilberPink.Coordinates
