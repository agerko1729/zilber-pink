import ZilberPink.EARank
import ZilberPink.ENFiltration
import ZilberPink.MTVariationQuotient
import ZilberPink.GradeProjection
import ZilberPink.LieIdeal

/-!
# Recovering the orbit on a quotient of the endomorphism space

The section need only contain the brackets of the point Lie
algebra with the Hodge grading. If the differential dies on
the quotient, these brackets vanish. This forces the original
tangent to lie in the parabolic.
-/

namespace ZilberPink.Coordinates.EndHodge

open scoped Matrix.Norms.Elementwise

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
    {P : MTQuotient (r * r) s}

theorem ad_mulVec_pack (X T : Mat r) : (ad X).mulVec (pack T) = pack (X * T - T * X) := by
  rw [← pack_unpack ((ad X).mulVec (pack T))]
  congr 1
  rw [ad, Matrix.sub_mulVec]
  change unpack ((pair X 1).mulVec (pack T)) - unpack ((pair 1 X).mulVec (pack T)) = _
  rw [unpack_mulVec, unpack_mulVec, unpack_pack, one_mul, mul_one]

theorem parabolic_of_commute_grade (hB : B.det ≠ 0) (X : Mat r)
    (he : X * grade w a B = grade w a B * X) : X ∈ parabolic a B := by
  have hz : GradeProjection.bracket (grade w a B) X = 0 := sub_eq_zero.mpr he.symm
  rw [← endFiltration_zero, mem_endFiltration_iff hB]
  intro i j hij
  have h := GradeProjection.bracket_coord w a hB X i j
  rw [hz, map_zero, Matrix.zero_apply] at h
  have hn : ((2 * (a i - a j) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * (a i - a j) ≠ 0 by omega)
  exact (mul_eq_zero.mp h.symm).resolve_left hn

theorem orbit_rank_of_brackets (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hc : P.Compatible 0 (label a) (action B) b C)
    (h : ∀ X ∈ lie (pointGroup w a B),
      pack (X * grade w a B - grade w a B * X) ∈ P.sectionMap.mulVecLin.range) :
    Filtered.rank (parabolicSpace b C) (lieSpace (rational_pointGroup 0 b C hC)) =
      Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB)) := by
  have he := action_det_ne hB
  let G := rational_pointGroup 0 (label a) (action B) he
  have hs := hc.filtered_strict he hC G (torus_le_pointGroup _ _ _) (fun _ hT => hc.respects_lie he hT)
  have hk : lieSpace G ⊓ P.l.ker ≤ parabolicSpace (label a) (action B) := by
    rintro T ⟨hT, ht⟩
    have hq := hc.respects_lie he hT
    unfold MTQuotient.Respects at hq
    rw [LinearMap.mem_ker.mp ht, Matrix.zero_mul] at hq
    rw [← map_lieSpace w a hB] at hT
    obtain ⟨X, hx, hx'⟩ := hT
    change fderiv ℂ action 1 X = T at hx'
    rw [fderiv_action_apply] at hx'
    subst T
    let Y := grade w a B
    obtain ⟨v, hv⟩ := h X hx
    change P.sectionMap.mulVec v = pack (X * Y - Y * X) at hv
    have hv' : v = 0 := by
      rw [← Matrix.one_mulVec v, ← P.right_inv, ← Matrix.mulVec_mulVec, hv, ← ad_mulVec_pack,
        Matrix.mulVec_mulVec, hq, Matrix.zero_mulVec]
    rw [hv', Matrix.mulVec_zero] at hv
    have hf : X * Y - Y * X = 0 := by
      rw [← unpack_pack (X * Y - Y * X), ← hv]
      rfl
    exact (ad_mem_parabolic_iff hB X).mpr (parabolic_of_commute_grade hB X (sub_eq_zero.mp hf))
  have hd := hs.rank_sub_image
  rw [Filtered.rank_eq_zero_of_le hk, hc.map_lieSpace he hC, orbit_rank w a hB] at hd
  exact (sub_eq_zero.mp hd).symm

end ZilberPink.Coordinates.EndHodge
