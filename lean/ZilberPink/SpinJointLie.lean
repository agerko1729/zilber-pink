import ZilberPink.SpinJointAction
import ZilberPink.LieInclusion

/-! At orbit rank one, the point Lie algebra is the full space of ternary infinitesimal isometries. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

abbrev L {r : ℕ} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r} (hB : Polarized 0 a Q B) :=
  lieSpace (rational_pointGroup 0 a B hB.basis)

abbrev rank {r : ℕ} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r} (hB : Polarized 0 a Q B) : ℤ :=
  Filtered.rank (parabolicSpace a B) (L hB)

variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}

theorem lie_skew (hB : Polarized 0 a Q B) : L hB ≤ skew (Q.map ι) := by
  intro T hT
  exact lie_formIsometries (lieSpace_mono (rational_pointGroup 0 a B hB.basis)
    (rational_formIsometries _) (hB.pointGroup_le_isometries rfl) hT)

theorem skew_bound (hB : Polarized 0 a Q B) : finrank ℂ (skew (Q.map ι)) ≤ 3 :=
  (SpinFull.finrank_skew _ hB.form_unit (SpinFull.form_symm hB rfl) _ (fun _ h => h)).trans_eq SpinFull.card_three

theorem rank_one_dimension (hB : Polarized 0 a Q B) (hr : rank hB = 1) : finrank ℂ (L hB) = 3 := by
  let A := grade 0 a B
  let f := GradeProjection.bracket A
  have he : (finrank ℂ ((L hB).map f) : ℤ) = 2 * rank hB :=
    grading_orbit_rank _ hB (torus_le_pointGroup _ _ _)
  rw [hr] at he
  have hn : A ≠ 0 := by
    intro h
    have hz : (L hB).map f = ⊥ := by
      apply bot_unique
      rintro _ ⟨T,_,rfl⟩
      change A*T-T*A = 0
      rw [h,zero_mul,mul_zero,sub_self]
    rw [hz,finrank_bot] at he
    omega
  have hm : A ∈ L hB ⊓ f.ker := ⟨grade_mem_lie 0 a B hB.basis,sub_self _⟩
  have hh : finrank ℂ ↥(L hB ⊓ f.ker) ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero.mp h] at hm
    exact hn hm
  have hi := (Submodule.finrank_mono (lie_skew hB)).trans (skew_bound hB)
  have hd := Filtered.map_add_kernel f (L hB)
  omega

theorem lie_range (hB : Polarized 0 a Q B) (hr : rank hB = 1) : L hB = (op Q).range := by
  have hi : (op Q).range ≤ skew (Q.map ι) := by
    rintro _ ⟨v,rfl⟩
    exact op_skew hB.form_unit (SpinFull.form_symm hB rfl) v
  have hd : finrank ℂ (op Q).range = 3 := by
    rw [LinearMap.finrank_range_of_inj (op_injective hB.form_unit),finrank_pi,Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_le (lie_skew hB)
    ((skew_bound hB).trans_eq (rank_one_dimension hB hr).symm)).trans
      (Submodule.eq_of_le_of_finrank_le hi ((skew_bound hB).trans_eq hd.symm)).symm

theorem op_mem (hB : Polarized 0 a Q B) (hr : rank hB = 1) (v : Vec 3) : op Q v ∈ L hB := by
  rw [lie_range hB hr]
  exact ⟨v,rfl⟩

theorem central_zero (hB : Polarized 0 a Q B) (hr : rank hB = 1) {X : Mat 3}
    (hx : X ∈ L hB) (h : ∀ T ∈ L hB, Commute T X) : X = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply op_injective hB.form_unit
  rw [op_bracket hB.form_unit (lie_skew hB hx),zero_mulVec,map_zero,(h _ (op_mem hB hr v)).eq,sub_self]

end
end ZilberPink.Fuchsian.SpinSquare.Joint
