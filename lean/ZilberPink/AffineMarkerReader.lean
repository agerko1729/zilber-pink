import ZilberPink.AffineMarkerBase
import ZilberPink.AffineMarkerProper
import ZilberPink.BBTFactor

/-!
# Recovery of the modular coordinates forces the period map to be a closed embedding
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

open DomainQuotient
variable {p} {hp : p ≠ 0} {r : ℕ} {V : Variation (base p hp).M r} {z : (base p hp).X}
  {Γ : Subgroup (RationalChange r)} {hg : V.monodromyGroup z ≤ Γ}

structure Reader (V : Variation (base p hp).M r) (hg : V.monodromyGroup z ≤ Γ) where
  read : Index d → DomainQuotient Γ (V.hodgeDomain z) → ℂ
  continuous : ∀ a, Continuous (read a)
  analytic : ∀ a u, Holomorphic univ u (read a)
  eval : ∀ a x, read a (V.hodgePeriodMap hg (base p hp).smooth ((base p hp).M.point x)) =
    values p (back (cut p) x) a

theorem Reader.closed (R : Reader V hg) (hl : V.DomainLevel (base p hp).smooth z Γ) :
    Topology.IsClosedEmbedding (V.hodgePeriodMap hg (base p hp).smooth) := by
  letI := V.t2Space_domain (base p hp).smooth hg hl
  let f := V.hodgePeriodMap hg (base p hp).smooth
  let g u := fun a => R.read a u
  let e := (points (cut p)).symm
  have he : g ∘ f = values p ∘ e := funext fun u => funext fun a => R.eval a ((base p hp).M.value u)
  have hi : Injective (g ∘ f) := by rw [he];exact (injective_values p).comp e.injective
  have ht : IsProperMap (g ∘ f) := by rw [he];exact (proper_values p).comp e.isProperMap
  have hf := V.continuous_hodgePeriodMap hg (base p hp).smooth
  exact .of_continuous_injective_isClosedMap hf (fun _ _ h => hi (congrArg g h))
    (isProperMap_of_comp_of_t2 hf (continuous_pi R.continuous) ht).isClosedMap

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
