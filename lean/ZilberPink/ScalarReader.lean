import ZilberPink.ScalarValues
import ZilberPink.BBTFactor

/-!
# A closed period embedding from holomorphic modular projections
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

open DomainQuotient
variable {F v} {r : ℕ} {V : Variation (F.base v).M r} {z : (F.base v).X}
  {Γ : Subgroup (RationalChange r)} {hg : V.monodromyGroup z ≤ Γ}

structure Reader (V : Variation (F.base v).M r) (hg : V.monodromyGroup z ≤ Γ) where
  read : Index A → DomainQuotient Γ (V.hodgeDomain z) → ℂ
  continuous : ∀ a, Continuous (read a)
  analytic : ∀ a u, Holomorphic univ u (read a)
  eval : ∀ a x, read a (V.hodgePeriodMap hg (F.base v).smooth ((F.base v).M.point x)) =
    F.values v ((F.base v).M.point x) a

theorem Reader.closed (R : Reader V hg) (hv : Injective v) (hl : V.DomainLevel (F.base v).smooth z Γ) :
    Topology.IsClosedEmbedding (V.hodgePeriodMap hg (F.base v).smooth) := by
  letI := V.t2Space_domain (F.base v).smooth hg hl
  let f := V.hodgePeriodMap hg (F.base v).smooth
  let g u := fun a => R.read a u
  have he : g ∘ f = F.values v := funext fun u => funext fun a => R.eval a ((F.base v).M.value u)
  have hi : Injective (g ∘ f) := by rw [he];exact F.injective_values v hv
  have ht : IsProperMap (g ∘ f) := by rw [he];exact F.proper_values v
  have hf := V.continuous_hodgePeriodMap hg (F.base v).smooth
  exact .of_continuous_injective_isClosedMap hf (fun _ _ h => hi (congrArg g h))
    (isProperMap_of_comp_of_t2 hf (continuous_pi R.continuous) ht).isClosedMap

end ScalarChart
end
end ZilberPink.Coordinates
