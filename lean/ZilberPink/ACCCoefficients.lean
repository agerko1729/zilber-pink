import ZilberPink.ACCPolynomials

/-!
# Base change and integral coefficient bounds

Coefficients in the monomial presentation are the
ordinary polynomial coefficients in any ring.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

namespace Poly

variable {K T : Type} [CommRing K] [CommRing T]

theorem exponent_surjective : Function.Surjective (exponent (r := r) (d := d)) :=
  (Fintype.equivFin _).symm.surjective

theorem coordinate_eq (p : Poly K r d) (i : Fin (width r d)) :
    (decode K r d).symm p i = p.val.coeff (exponent i).val := by
  change (basis K r d).equivFun p i = _
  rw [Basis.equivFun_apply]
  let b : Basis (exponents r d) K (Poly K r d) := basisRestrictSupport K _
  have he : (basis K r d).repr p i = b.repr p (exponent i) := b.repr_reindex_apply p (Fintype.equivFin _) i
  rw [he]
  rfl

theorem coeff_decode (v : Fin (width r d) → K) (i : Fin (width r d)) :
    (decode K r d v).val.coeff (exponent i).val = v i := by
  rw [← coordinate_eq,LinearEquiv.symm_apply_apply]

theorem coeff_outside (p : Poly K r d) {e : Fin r × Fin r →₀ ℕ} (he : e ∉ exponents r d) :
    p.val.coeff e = 0 := by
  by_contra hc
  exact he ((le_totalDegree (mem_support_iff.mpr hc)).trans ((mem_restrictTotalDegree _ _ _).mp p.property))

theorem map_decode (f : K →+* T) (v : Fin (width r d) → K) :
    MvPolynomial.map f (decode K r d v).val = (decode T r d (f ∘ v)).val := by
  ext e
  rw [coeff_map]
  by_cases h : e ∈ exponents r d
  · obtain ⟨i,hi⟩ := exponent_surjective ⟨e,h⟩
    rw [← show (exponent i).val = e from congrArg Subtype.val hi,coeff_decode,coeff_decode]
    rfl
  rw [coeff_outside _ h,coeff_outside _ h,map_zero]

theorem coeff_bound (v : ShortRows.ZVec (width r d)) (e : Fin r × Fin r →₀ ℕ) :
    ((decode ℤ r d v).val.coeff e).natAbs ≤ ShortRows.height v := by
  by_cases h : e ∈ exponents r d
  · obtain ⟨i,hi⟩ := exponent_surjective ⟨e,h⟩
    rw [← show (exponent i).val = e from congrArg Subtype.val hi,coeff_decode]
    exact ShortRows.entry_le_height _ _
  rw [coeff_outside _ h,Int.natAbs_zero]
  exact Nat.zero_le _

end Poly

end MatrixRows

end
end ZilberPink.DyadicOrbit
