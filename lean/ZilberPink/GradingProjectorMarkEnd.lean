import ZilberPink.GradingProjectorMarkTransport
import ZilberPink.ComparisonImagesEnd
import ZilberPink.AVAdjoint

/-! In the endomorphism lattice an integral isometry transports a projector with its clearing denominator unchanged. -/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix Set Function Filter
open scoped Topology
noncomputable section

open EndHodge
variable {r : ℕ} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {R R' : Submodule ℂ (Mat r)}

theorem endChange_image (e : RationalChange r) (he : e.act '' (R : Set (Mat r)) = (R' : Set (Mat r))) :
    e.endChange.l.mulVec '' (subspace R : Set (Vec (r*r))) = (subspace R' : Set (Vec (r*r))) := by
  have heq (v : Vec (r*r)) : unpack (e.endChange.l.mulVec v) = e.act (unpack v) := by
    change unpack ((pair e.l (e.l)⁻¹).mulVec v) = _
    rw [unpack_mulVec,Matrix.inv_eq_right_inv e.lv]
    rfl
  apply subset_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    change unpack (e.endChange.l.mulVec v) ∈ R'
    rw [heq]
    exact he.le ⟨_,hv,rfl⟩
  · intro v hv
    obtain ⟨T,hT,ht⟩ := he.ge (show unpack v ∈ R' from hv)
    refine ⟨pack T,?_,(unpackEquiv r).injective ?_⟩
    · change unpack (pack T) ∈ R
      rwa [unpack_pack]
    change unpack (e.endChange.l.mulVec (pack T)) = unpack v
    rwa [heq,unpack_pack]

theorem Projector.exists_marked (P : Projector (form Q) (subspace R))
    {e : RationalChange r} (hi : e.integral) (hQ : Q.det ≠ 0) (hQ' : Q'.det ≠ 0)
    (hp : ∀ u v, pairing Q' (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (he : e.act '' (R : Set (Mat r)) = (R' : Set (Mat r))) :
    ∃ P' : Projector (form Q') (subspace R'), P'.val = e.endChange.act P.val ∧
      ∀ d : ℤ, FixedSpan.Integral ((d:ℂ) • P.val) → FixedSpan.Integral ((d:ℂ) • P'.val) := by
  let P' := P.transport e.endChange (pairing_transport hQ' hQ hp) (endChange_image e he)
  exact ⟨P',rfl,fun _ hd => integral_conjugate (RationalChange.endChange_integral hi) hd⟩

end
end ZilberPink.Coordinates.GradingProjector
