import ZilberPink.LineJetFlags
import ZilberPink.LineJetOperation

/-! A filtered map of horizontal germs induces the same map on all the
truncated jet modules and hence on their Plücker lines. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet.Flow

open Coordinates Filter Matrix OrbitDescent OrbitDescent.Jet
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) {x : ℂ} {A B : FilteredLine.Data r}
    (F : Flow A x) (G : Flow B x) {M : Mat r}

theorem slot_mem {j k : Fin r} (h : a j ≤ a k) (t : ℂ) :
    (F.reverse t).col k ∈ (F.flag a j t).mulVecLin.range := by
  let l := (index a j).symm ⟨k,h⟩
  refine ⟨Pi.single l 1,?_⟩
  change (F.flag a j t).mulVec _ = _
  rw [mulVec_single_one]
  ext i
  simp only [Matrix.col_apply,flag,l,Equiv.apply_symm_apply]

theorem flag_mapped {t : ℂ} (ht : (G.direct t).det ≠ 0)
    (hu : upper a (G.direct t * M * F.reverse t)) (j : Fin r) :
    (F.flag a j t).mulVecLin.range.map M.mulVecLin ≤ (G.flag a j t).mulVecLin.range := by
  rw [range_mulVecLin,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  let y := M.mulVec ((F.reverse t).col (index a j k).val)
  change y ∈ (G.flag a j t).mulVecLin.range
  have hy : y = (G.reverse t).mulVec ((G.direct t).mulVec y) := by
    rw [reverse,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mulVec]
  rw [hy,columns]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases le_or_gt (a j) (a i) with hi | hi
  · exact Submodule.smul_mem _ _ (G.slot_mem a hi t)
  have hz : (G.direct t).mulVec y i = 0 := by
    rw [show y = M.mulVec _ from rfl,mulVec_mulVec]
    exact hu _ _ (hi.trans_le (index a j k).property)
  rw [hz,zero_smul]
  exact Submodule.zero_mem _

theorem jets_of_upper (hM : M.det ≠ 0)
    (hu : ∀ᶠ t in 𝓝 x, upper a (DiskFlow.connect F.U G.U M t)) (j : Fin r) (l : ℕ) :
    LineMoves (F.flagTensor a j l) (G.flagTensor a j l) M := by
  apply (lineMoves_plucker_iff (F.independent_jets a j l) (G.independent_jets a j l) hM).mpr
  apply Submodule.eq_of_le_of_finrank_le
  · rw [range_jetMatrix (F.entries a j) (F.independent a j),range_jetMatrix (G.entries a j) (G.independent a j)]
    rintro _ ⟨_,⟨f,hf,he,rfl⟩,rfl⟩
    refine ⟨fun t => M.mulVec (f t),analytic_action analyticAt_const hf,?_,truncate_mulVec M hf l⟩
    filter_upwards [G.direct_eq,(translate x).eventually hu,he] with t ht hk hv
    exact F.flag_mapped a G ht.1 hk j ⟨_,hv,rfl⟩
  rw [← range_columnsAct,range_mulVecLin,range_mulVecLin,
    finrank_span_eq_card (G.independent_jets a j l),
    finrank_span_eq_card (independent_columnsAct (F.independent_jets a j l) hM)]

end
end ZilberPink.Fuchsian.FilteredLine.LineJet.Flow
