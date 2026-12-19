import ZilberPink.CMClassAction
import ZilberPink.AATHeight

/-!
# Integral isometries associated to modular substitutions
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

open Coordinates UpperCharts
variable {z : ℂ}

def modularChange (g : SL(2,ℤ)) : RationalChange 2 := by
  let f := Int.castRingHom ℂ
  let V := (g : MatZ).map f
  let W := (g⁻¹ : SL(2,ℤ)).val.map f
  have he : V*W = 1 := by
    unfold V W
    rw [← Matrix.map_mul,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]
    simp
  exact ⟨V,W,he,mul_eq_one_comm.mp he,fun i j => ⟨g i j,by simp [V,f]⟩,
    fun i j => ⟨(g⁻¹ : SL(2,ℤ)) i j,by simp [W,f]⟩⟩

theorem modularChange_integral (g : SL(2,ℤ)) : (modularChange g).integral :=
  ⟨fun i j => ⟨g i j,rfl⟩,fun i j => ⟨(g⁻¹ : SL(2,ℤ)) i j,rfl⟩⟩

theorem modularChange_isometry (g : SL(2,ℤ)) (v w : Vec 2) :
    pairing form ((modularChange g).l.mulVec v) ((modularChange g).l.mulVec w) = pairing form v w := by
  let T := (modularChange g).l
  have hd : T.det = 1 := by
    change ((Int.castRingHom ℂ).mapMatrix (g : MatZ)).det = _
    rw [← RingHom.map_det,g.property,map_one]
  have he : pairing form (T.mulVec v) (T.mulVec w) = T.det * pairing form v w := by
    simp only [alternating,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
    ring
  rwa [hd,one_mul] at he

private theorem maps_line (g : SL(2,ℤ)) (hz : 0 < z.im) :
    Set.MapsTo (modularChange g).l.mulVec (step label (splitting z) 1) (step label (splitting (frac g z)) 1) := by
  have he : row g z 0 = frac g z * row g z 1 :=
    (div_mul_cancel₀ _ (row_ne (by rw [g.property]; exact zero_lt_one) hz)).symm
  let T := (modularChange g).l
  change T 0 0*z+T 0 1 = frac g z*(T 1 0*z+T 1 1) at he
  intro v hv
  apply (step_one _ _ _).mpr
  change (T.mulVec v) 0 = frac g z * (T.mulVec v) 1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,(step_one _ _ _).mp hv]
  linear_combination v 1 * he

theorem modularChange_group (g : SL(2,ℤ)) (hz : 0 < z.im) :
    pointGroup 1 label ((modularChange g).l * splitting z) = pointGroup 1 label (splitting (frac g z)) := by
  let e := modularChange g
  have hd : 0 < (g:MatZ).det := by rw [g.property]; exact zero_lt_one
  have hy := frac_pos hd hz
  have hB := (polarized hz).of_rational_isometry (polarized hy) e (modularChange_isometry g)
  have hc := polarized hy
  apply pointGroup_eq_of_pieces_eq _ _ _ _ _
  apply hB.piece_eq_of_step_eq hc
  apply same_steps hB.basis hc.basis
  rw [show step label (e.l * splitting z) 1 = e.l.mulVec '' step label (splitting z) 1 from columnSpace_mul ..]
  refine Set.Subset.antisymm (maps_line g hz).image_subset ?_
  have he : frac (g⁻¹ : SL(2,ℤ)) (frac g z) = z := by
    rw [← frac_mul _ hd hz,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
    simp [frac,row]
  intro v hv
  have hv' := maps_line g⁻¹ hy hv
  rw [he] at hv'
  exact ⟨e.v.mulVec v,hv',by rw [Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec]⟩

end
end ZilberPink.Legendre.CM
