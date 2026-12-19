import ZilberPink.CMIndexGalois
import ZilberPink.LegendreDeltaIntegral

/-!
# The conjugates and degree of a singular modulus
-/

namespace ZilberPink.Legendre

open Set CM Delta Polynomial
noncomputable section

def CM.singularValues (m : ℕ) : Set ℂ := (fun z => J z+768) '' primitivePoints m

theorem conjugates_jInvariant {x : ℂ} (hx : x ∈ exceptional) :
    range (fun σ : ℂ ≃+* ℂ => σ (jInvariant x)) = singularValues (discIndex x) := by
  ext y
  constructor
  · rintro ⟨σ,rfl⟩
    have ht := parameterPoints_stable (mem_discIndex hx) σ
    exact ⟨_,ht.2,(J_patch _ (Patch.covers ht.1.1 ht.1.2.1)).trans (map_jInvariant _ _).symm⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨σ,hσ⟩ := exists_conjugate_value hx hz
  exact ⟨σ,(map_jInvariant _ _).trans hσ⟩

private theorem minpoly_eq_orbit {x : ℂ} (hx : IsIntegral ℤ x) :
    (minpoly ℚ x).rootSet ℂ = range (fun σ : ℂ ≃+* ℂ => σ x) := by
  have hq : IsIntegral ℚ x := hx.tower_top
  ext y
  rw [(minpoly.monic hq).mem_rootSet]
  constructor
  · intro h
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,aeval_map_algebraMap] at h
    exact automorphism_of_integral_root hx ⟨_,minpoly.monic hx,h⟩ h
  rintro ⟨σ,rfl⟩
  exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom x (minpoly ℚ x)).trans (by rw [minpoly.aeval,map_zero])

theorem rootSet_jInvariant {x : ℂ} (hx : x ∈ exceptional) :
    (minpoly ℤ (jInvariant x)).rootSet ℂ = singularValues (discIndex x) := by
  have hi := exceptional_integral_j hx
  have hq : IsIntegral ℚ (jInvariant x) := hi.tower_top
  rw [← conjugates_jInvariant hx,← minpoly_eq_orbit hi]
  ext y
  rw [(minpoly.monic hi).mem_rootSet,(minpoly.monic hq).mem_rootSet,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,aeval_map_algebraMap]

theorem degree_jInvariant {x : ℂ} (hx : x ∈ exceptional) :
    (minpoly ℚ (jInvariant x)).natDegree = (singularValues (discIndex x)).ncard := by
  classical
  have hi := exceptional_integral_j hx
  have hq : IsIntegral ℚ (jInvariant x) := hi.tower_top
  rw [← conjugates_jInvariant hx,← minpoly_eq_orbit hi,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact (card_rootSet_eq_natDegree (K := ℂ) (minpoly.irreducible hq).separable (IsAlgClosed.splits _)).symm

end
end ZilberPink.Legendre
