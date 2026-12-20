import ZilberPink.BKUFieldPositiveNormalizer
import ZilberPink.GenericMarking
import ZilberPink.MOTransport
import ZilberPink.MTPullbackRanks

/-!
# The point Lie projector as a monodromy invariant at full Lie dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

open EndHodge

theorem fixed_gradingVector {z : B.X} (h : V.dimPointLie z = V.data.g (whole B.X))
    (γ : Path (B.M.point z) (B.M.point z)) :
    (V.endomorphisms.endomorphisms.transportChange γ).l.mulVec (V.gradingVector z) = V.gradingVector z := by
  let e := V.transportChange γ
  have hg : MapsTo e.act (V.markedGroup z z) (V.markedGroup z z) := by
    rw [← V.genericGroup_eq_of_max B.smooth h]
    exact V.transport_maps_genericGroup γ
  have he : e.l⁻¹ = e.v := by
    conv_rhs => rw [← one_mul e.v, ← e.l.nonsing_inv_mul (isUnit_iff_ne_zero.mpr e.det_left_ne_zero),
      mul_assoc, e.lv, mul_one]
  have hm : e.l ∈ groupNormalizer (V.markedGroup z z) := by
    refine ⟨e.det_left_ne_zero,fun A hA => ?_⟩
    rw [he]
    exact hg hA
  rw [end_transport,end_transport]
  exact V.gradingVector_fixed z ((V.markedGroup_rational (V.covers z)).groupNormalizer_le hm)

theorem finiteOrbit_gradingVector {z : B.X} (h : V.dimPointLie z = V.data.g (whole B.X)) :
    V.endomorphisms.endomorphisms.FiniteMonodromyOrbit z (V.gradingVector z) := by
  apply (finite_singleton (V.gradingVector z)).subset
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  exact V.fixed_gradingVector h γ

variable {A : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (z : A.X)

theorem pullback_gradingVector :
    (V.pullback hf).gradingVector z = V.gradingVector (f z) := rfl

theorem pullback_endomorphisms :
    V.endomorphisms.pullback hf = (V.pullback hf).endomorphisms := rfl
end Variation

end
end ZilberPink.Coordinates
