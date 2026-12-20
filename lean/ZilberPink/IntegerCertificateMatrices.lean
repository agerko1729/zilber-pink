import ZilberPink.IntegerCertificateLinear

/-!
# A rank test expressed by one matrix identity
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
namespace LinearCertificate
variable {E F G T : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype T]

variable (A : Matrix F E ℂ) (B : Matrix G E ℂ) (D : Matrix G T ℂ)

theorem factor_iff : A.mulVecLin.ker.map B.mulVecLin ≤ D.mulVecLin.range ↔
    ∃ (U : Matrix T E ℂ) (V : Matrix G F ℂ), D*U + V*A = B := by
  constructor
  · intro h
    obtain ⟨U,V,he⟩ := factor_modulo A.mulVecLin B.mulVecLin D.mulVecLin h
    refine ⟨LinearMap.toMatrix' U,LinearMap.toMatrix' V,Matrix.ext_iff_mulVec.mpr fun x => ?_⟩
    rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun he x
  rintro ⟨U,V,he⟩ _ ⟨a,ha,rfl⟩
  refine ⟨U.mulVec a,?_⟩
  change A.mulVec a = 0 at ha
  change D.mulVec (U.mulVec a) = B.mulVec a
  rw [←he,add_mulVec,←mulVec_mulVec,←mulVec_mulVec,ha,mulVec_zero,add_zero]
end LinearCertificate
end
end ZilberPink.Coordinates
