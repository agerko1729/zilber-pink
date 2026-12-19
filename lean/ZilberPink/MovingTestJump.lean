import ZilberPink.ACZBelow
import ZilberPink.Filtered

/-! # Dimensions of subspaces on a weight graded piece -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N)

def gradedSpace (U : Submodule ℂ (Vec r)) (k : ℤ) : Submodule ℂ (Vec r) :=
  (U ⊓ D.level k).map (D.project k).mulVecLin

def jump (U : Submodule ℂ (Vec r)) (k : ℤ) : ℤ :=
  (finrank ℂ ↥(U ⊓ D.level k) : ℤ) - finrank ℂ ↥(U ⊓ D.level (k-1))

theorem jump_eq (U : Submodule ℂ (Vec r)) (k : ℤ) :
    D.jump U k = (finrank ℂ (D.gradedSpace U k) : ℤ) := by
  have he : U ⊓ D.level k ⊓ (D.project k).mulVecLin.ker = U ⊓ D.level (k-1) := by
    apply le_antisymm
    · rintro v ⟨⟨hu,hv⟩,hz⟩
      exact ⟨hu,D.mem_prev k hv hz⟩
    rintro v ⟨hu,hv⟩
    exact ⟨⟨hu,D.level_mono (by omega) hv⟩,D.project_above ((D.mem_level _ _).mp hv) (by omega)⟩
  have h := Filtered.map_add_kernel (D.project k).mulVecLin (U ⊓ D.level k)
  rw [he] at h
  unfold jump gradedSpace
  rw [← h,Nat.cast_add,add_sub_cancel_right]

theorem gradedSpace_le (U : Submodule ℂ (Vec r)) (k : ℤ) :
    D.gradedSpace U k ≤ D.gradedSpace ⊤ k :=
  Submodule.map_mono (inf_le_inf_right _ le_top)

theorem mem_gradedSpace_top (k : ℤ) (v : Vec r) :
    v ∈ D.gradedSpace ⊤ k ↔ ∀ s, D.grade s ≠ k → D.B.coord s v = 0 := by
  constructor
  · rintro ⟨u,_,rfl⟩ s hs
    change D.B.coord s ((D.project k).mulVec u) = 0
    rw [D.project_coord,if_neg hs]
  intro h
  refine ⟨v,⟨Submodule.mem_top,(D.mem_level _ _).mpr fun s hs => h s hs.ne'⟩,?_⟩
  change (D.project k).mulVec v = v
  apply D.coord_ext
  intro s
  rw [D.project_coord]
  split
  · rfl
  exact (h s ‹_›).symm

private def reflect (s : D.Index) : D.Index := ⟨s.1,s.2.rev⟩

private theorem grade_reflect (s : D.Index) : D.grade (D.reflect s) = -D.grade s := by
  change (D.l s.1:ℤ) - 2 * (s.2.rev.val:ℤ) = -((D.l s.1:ℤ) - 2 * (s.2.val:ℤ))
  rw [Fin.val_rev]
  have h := s.2.isLt
  omega

private def switch : Vec r →ₗ[ℂ] Vec r :=
  D.B.equivFun.symm.toLinearMap.comp (LinearMap.pi (fun s => D.B.coord (D.reflect s)))

private theorem switch_coord (s : D.Index) (v : Vec r) :
    D.B.coord s (D.switch v) = D.B.coord (D.reflect s) v := by
  change D.B.equivFun (D.B.equivFun.symm _) s = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem jump_top_neg (k : ℤ) : D.jump ⊤ (-k) = D.jump ⊤ k := by
  have hi : Function.Injective D.switch := by
    apply Function.Involutive.injective
    intro v
    apply D.coord_ext
    rintro ⟨i,t⟩
    rw [D.switch_coord,D.switch_coord]
    simp only [reflect,Fin.rev_rev]
  have hh (k : ℤ) : D.jump ⊤ k ≤ D.jump ⊤ (-k) := by
    let W := D.gradedSpace ⊤ k
    have hm : W.map D.switch ≤ D.gradedSpace ⊤ (-k) := by
      rintro _ ⟨v,hv,rfl⟩
      refine (D.mem_gradedSpace_top _ _).mpr fun s hs => ?_
      rw [D.switch_coord]
      apply (D.mem_gradedSpace_top _ _).mp hv
      rw [D.grade_reflect]
      omega
    have he := Filtered.map_add_kernel D.switch W
    rw [LinearMap.ker_eq_bot.mpr hi,inf_bot_eq,finrank_bot,add_zero] at he
    rw [D.jump_eq,D.jump_eq,← he]
    exact Int.ofNat_le.mpr (Submodule.finrank_mono hm)
  exact le_antisymm (by simpa only [neg_neg] using hh (-k)) (hh k)

end
end ZilberPink.Coordinates.WeightEstimate.Chains
