import ZilberPink.SpinJointRank

/-! The obstruction to an isometry between matched ternary structures is the determinant square class. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}

theorem ratio_of_isometry (hQ : Q.det ≠ 0) {e : RationalChange 3}
    (he : ∀ u v, pairing S (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v) :
    S.det / Q.det = (e.rationalLeft.det⁻¹)^2 := by
  have hm := (pairing_isometry_iff S Q e.l).mp he
  have hk := congrArg Matrix.det hm
  rw [det_mul,det_mul,det_transpose,←e.map_rationalLeft,
    show (e.rationalLeft.map ι).det = (e.rationalLeft.det:ℂ) from ((ι).map_det _).symm,
    show (S.map ι).det = (S.det:ℂ) from ((ι).map_det _).symm,
    show (Q.map ι).det = (Q.det:ℂ) from ((ι).map_det _).symm] at hk
  have hd : e.rationalLeft.det * S.det * e.rationalLeft.det = Q.det := by exact_mod_cast hk
  field_simp [hQ,e.det_rationalLeft_ne_zero]
  linear_combination hd

theorem remove_square {e : RationalChange 3} {d : ℚ} (hd : d ≠ 0)
    (he : ∀ u v, pairing S (e.l.mulVec u) (e.l.mulVec v) = (d:ℂ)^2 * pairing Q u v)
    (hp : e.l.mulVec '' piece a B 1 = piece b C 1) :
    ∃ f : RationalChange 3, (∀ u v, pairing S (f.l.mulVec u) (f.l.mulVec v) = pairing Q u v) ∧
      f.l.mulVec '' piece a B 1 = piece b C 1 := by
  have hn : (d:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd
  have hu : (d⁻¹ • e.rationalLeft).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd)) e.det_rationalLeft_ne_zero
  let f := changeOfMatrix (d⁻¹ • e.rationalLeft) hu
  have hl : f.l = (d:ℂ)⁻¹ • e.l := by
    rw [←e.map_rationalLeft]
    ext i j
    change ((d⁻¹ * e.rationalLeft i j : ℚ):ℂ) = (d:ℂ)⁻¹ * (e.rationalLeft i j:ℂ)
    push_cast
    rfl
  refine ⟨f,?_,?_⟩
  · intro u v
    rw [hl,smul_mulVec,smul_mulVec,pairing_eq_dotProduct,mulVec_smul,smul_dotProduct,dotProduct_smul,
      ←pairing_eq_dotProduct,he,smul_eq_mul,smul_eq_mul]
    field_simp
  rw [hl,←hp]
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨(d:ℂ)⁻¹ • v,FiniteMonodromy.columns_smul hv _,by rw [smul_mulVec,mulVec_smul]⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨(d:ℂ) • v,FiniteMonodromy.columns_smul hv _,by rw [smul_mulVec,mulVec_smul,inv_smul_smul₀ hn]⟩

theorem isometry_iff (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C)
    (hs : Shape a) (ht : Shape b) (hb : rank hB = 1) (hc : rank hC = 1) :
    (∃ e : RationalChange 3, (∀ u v, pairing S (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v) ∧
      e.l.mulVec '' piece a B 1 = piece b C 1) ↔
      rank (hB.block hC) = 1 ∧ ∃ d : ℚ, S.det / Q.det = d^2 := by
  constructor
  · rintro ⟨e,he,hp⟩
    exact ⟨(rank_one_iff hB hC hs ht hb hc).mpr ⟨e,⟨1,one_ne_zero,fun u v => by rw [he,one_mul]⟩,hp⟩,
      _,ratio_of_isometry hB.nondegenerate he⟩
  rintro ⟨h,d,hd⟩
  obtain ⟨hn,e,_,he,hp⟩ := exists_similitude hB hC hs hb hc h
  have hu : d ≠ 0 := by
    intro hz
    simp [hd,hz] at hn
  rw [hd,Rat.cast_pow] at he
  exact remove_square hu he (hp 1)

end
end ZilberPink.Fuchsian.SpinSquare.Joint
