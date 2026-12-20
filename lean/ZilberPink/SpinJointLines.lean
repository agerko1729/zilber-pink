import ZilberPink.SpinJointGraph
import ZilberPink.SpinJointVolume
import ZilberPink.CMHeightGrade
import ZilberPink.NGComplex
import ZilberPink.SpinCrossPieces

/-! A joint Lie graph identifies all Hodge pieces by a positive rational similitude. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

open HodgeSum
variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}
variable {hB : Polarized 0 a Q B} {hC : Polarized 0 b S C}

theorem piece_iff_eigen (h : B.det ≠ 0) (p : ℤ) (v : Vec 3) :
    v ∈ piece a B p ↔ (grade 0 a B).mulVec v = ((2*p-0:ℤ):ℂ) • v := by
  refine ⟨grade_piece 0 h,fun he => (FiniteMonodromy.mem_columns h _ _).mpr ?_⟩
  intro i hi
  have hh := congrArg (fun u => B⁻¹.mulVec u i) he
  dsimp only at hh
  rw [grade,mulVec_mulVec,←mul_assoc,←mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    one_mul,←mulVec_mulVec,mulVec_diagonal,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hh
  by_contra hn
  have hk := Int.cast_injective (mul_right_cancel₀ hn hh)
  change a i ≠ p at hi
  omega

theorem Graph.pieces {e : RationalChange 3} (h : Graph hB hC e.l) (he : axis hB hC = ⊥)
    (p : ℤ) : e.l.mulVec '' piece a B p = piece b C p := by
  have hg : block (grade 0 a B) (grade 0 b C) ∈ L (hB.block hC) := by
    rw [←Legendre.CM.grade_block 0 a b hB.basis hC.basis]
    exact grade_mem_lie 0 _ _ (hB.block hC).basis
  have hh := h.intertwines he hg
  have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det e.l).mpr (isUnit_iff_ne_zero.mpr e.det_left_ne_zero))
  have hm (v : Vec 3) : e.l.mulVec v ∈ piece b C p ↔ v ∈ piece a B p := by
    rw [piece_iff_eigen hC.basis,piece_iff_eigen hB.basis,mulVec_mulVec,←hh,←mulVec_mulVec,←mulVec_smul,hi.eq_iff]
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (hm _).mpr hv
  intro hu
  have hh' : e.l.mulVec (e.v.mulVec u) = u := by rw [mulVec_mulVec,e.lv,one_mulVec]
  exact ⟨_,(hm _).mp (hh'.symm ▸ hu),hh'⟩

theorem exists_high (hB : Polarized 0 a Q B) (hs : Shape a) :
    ∃ v ∈ piece a B 1, v ≠ 0 := by
  obtain ⟨J⟩ := Rotation.exists_indices hB hs
  refine ⟨B.col J.i,?_,?_⟩
  · rw [←J.hi]
    exact column_in_piece _ _ _
  intro h
  have hh := congrArg B⁻¹.mulVec h
  rw [←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.basis),one_mulVec,mulVec_zero] at hh
  simpa using congrFun hh J.i

theorem positive_multiplier (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C) (hs : Shape a)
    {e : RationalChange 3} {d : ℚ} (hp : e.l.mulVec '' piece a B 1 = piece b C 1)
    (he : ∀ u v, pairing S (e.l.mulVec u) (e.l.mulVec v) = (d:ℂ) * pairing Q u v) : 0 < d := by
  obtain ⟨v,hv,hn⟩ := exists_high hB hs
  have hk : e.l.mulVec v ∈ piece b C 1 := hp ▸ mem_image_of_mem _ hv
  have ht := hC.positive _ _ hk (e.reverse.mulVec_v_ne_zero hn)
  rw [e.star_mulVec_l,he,mul_left_comm,Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero] at ht
  have hq : (0:ℝ) < d := pos_of_mul_pos_left ht (hB.positive _ _ hv hn).le
  exact_mod_cast hq

theorem exists_similitude (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C) (hs : Shape a)
    (hb : rank hB = 1) (hc : rank hC = 1) (he : rank (hB.block hC) = 1) :
    0 < S.det / Q.det ∧ ∃ e : RationalChange 3, e.l.det = ((S.det / Q.det:ℚ):ℂ) ∧
      (∀ u v, pairing S (e.l.mulVec u) (e.l.mulVec v) = ((S.det / Q.det:ℚ):ℂ) * pairing Q u v) ∧
      ∀ p, e.l.mulVec '' piece a B p = piece b C p := by
  have hz := axis_zero hB hC hc (he.trans hb.symm)
  obtain ⟨E,hE,hn⟩ := exists_graph hB hC hb hc hz
  obtain ⟨e,rfl⟩ := hE.exists_change hz hn
  have hr := congruence hB.form_unit hC.form_unit (fun v => hE.intertwines hz (hE v))
  have hd := det_ratio hB.nondegenerate hn hr
  rw [hd] at hr
  have hp := hE.pieces hz
  exact ⟨positive_multiplier hB hC hs (hp 1) (scaled_pairing hr),e,hd,scaled_pairing hr,hp⟩

end
end ZilberPink.Fuchsian.SpinSquare.Joint
