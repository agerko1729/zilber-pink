import ZilberPink.StrataTubeQuadratic
import ZilberPink.StrataTubeResidual

/-!
# Full arithmetic matches outside a universal exceptional section
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open AffinePrincipal PathCover.QuadraticSlice
variable {p : PrimeChart.Pol (d+1)} (hp : p ≠ 0) {a : Vec k}
    (ha : ∀ i, p.coeff i ∈ generated a) (x : AffinePrincipal.region p)

variable (V : WeightedVariation (AffinePrincipal.obj p hp).M 0) {z : (AffinePrincipal.obj p hp).X}
    (hv : V.V.FullMonodromyLie (AffinePrincipal.obj p hp).smooth z)

include ha hv in
theorem match_of_section (hx : x.val ∉ exceptionalSection a (d+1)) :
    into p x ∈ V.arithmeticFullMatches (A := AffinePrincipal.obj p hp) := by
  obtain ⟨P,f,hf,⟨t,ht⟩,he,hl⟩ := exists_good_curve hp ha x hx
  let B := ClosedFamily.plane P
  let A := AffinePrincipal.obj p hp
  let W := WeightedVariation.pullback hf V
  have hW : W.V.FullMonodromyLie B.smooth t :=
    Variation.FullMonodromyLie.pullback_of_loops (A := B) (B := A) hv hf (fun i => hl _) t
  obtain ⟨R⟩ := realization_of_not_alwaysExceptional he W.V
  have hm := W.arithmeticFullMatches_of_loopRealization (A := B) hW R
  have hh : t ∈ W.arithmeticFullMatches (A := B) := hm.ge (mem_univ _)
  rw [← ht]
  exact hh

include ha hv in
theorem meagre_missing_matches (h : a ∉ exceptionalCoefficients k) :
    IsMeagre ((AffinePrincipal.obj p hp).M.value ⁻¹' (V.arithmeticFullMatches (A := AffinePrincipal.obj p hp))ᶜ) := by
  have ho : IsOpen (AffinePrincipal.region p) := isOpen_ne_fun (p.continuous_eval) continuous_const
  let e := (points p).symm
  have hm := (exceptionalSection_meagre h (d+1)).preimage_of_isOpenMap continuous_subtype_val ho.isOpenMap_subtype_val
  apply (hm.preimage_of_isOpenMap e.continuous e.isOpenMap).mono
  intro t ht
  by_contra hn
  have hh := match_of_section hp ha (e t) V hv hn
  change into p (back p ((AffinePrincipal.model p).value t)) ∈ _ at hh
  rw [into_back] at hh
  exact ht hh

end TubeModel
end
end ZilberPink.Coordinates
