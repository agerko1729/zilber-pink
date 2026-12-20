import ZilberPink.SpinDimensionDefs
import ZilberPink.SpinGraphTransfer
import ZilberPink.SpinLiftLattice

/-! An upper half-plane parameter for the highest line of a rationally isotropic frame. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function WeightedVariation
noncomputable section


structure EllipticLift (F : Frame) where
  e : RationalChange 3
  split : SplitForm (e.pushPairing F.Q)
  τ : ℂ
  pos : 0 < τ.im
  top : axis τ ∈ piece F.label (e.l*F.H) 1

variable {F : Frame}

private def reverseSign : RationalChange 2 := changeOfMatrix !![-1,0;0,1] (by norm_num [det_fin_two])

private theorem oriented (e : RationalChange 3) (he : SplitForm (e.pushPairing F.Q)) (j : Fin 3)
    (hj : F.label j = 1) :
    ∃ g : RationalChange 3, SplitForm (g.pushPairing F.Q) ∧ 0 < ((g.l*F.H) 1 j / (g.l*F.H) 2 j).im := by
  have hB := e.polarized_pushPairing F.polarized
  have hn : (e.l*F.H).col j ≠ 0 := fun h => hB.basis (det_eq_zero_of_column_eq_zero j fun i => congrFun h i)
  have hh := he.top hB (by rw [hj];decide) (fun k => (F.shape.hi k).trans_eq hj.symm)
    (column_mem_step _ _ j) hn
  rcases lt_or_gt_of_ne hh.2.2 with ht | ht
  · refine ⟨squareChange reverseSign * e,he.squareChange reverseSign,?_⟩
    have h (A : Mat 3) : (sym reverseSign.l * A) 1 j = -A 1 j ∧ (sym reverseSign.l * A) 2 j = A 2 j := by
      simp [reverseSign,changeOfMatrix,Matrix.mul_apply,Fin.sum_univ_three,sym]
    change 0 < ((sym reverseSign.l * e.l * F.H) 1 j / (sym reverseSign.l * e.l * F.H) 2 j).im
    rw [mul_assoc,(h _).1,(h _).2,neg_div,Complex.neg_im]
    exact neg_pos.mpr ht
  exact ⟨e,he,ht⟩

theorem Frame.ellipticLift (F : Frame) (h : Isotropic F.Q) : Nonempty (EllipticLift F) := by
  obtain ⟨e,he⟩ := h.coordinates F.polarized.symmetric_three F.polarized.nondegenerate
  obtain ⟨j,hj⟩ := F.shape.top
  obtain ⟨g,hg,ht⟩ := oriented e he j hj
  let v := (g.l*F.H).col j
  have hb := g.polarized_pushPairing F.polarized
  have hn : v ≠ 0 := fun h => hb.basis (det_eq_zero_of_column_eq_zero j fun i => congrFun h i)
  have hv : v ∈ step F.label (g.l*F.H) (F.label j) := column_mem_step _ _ j
  have hp := hg.top hb (by rw [hj];decide) (fun k => (F.shape.hi k).trans_eq hj.symm) hv hn
  refine ⟨⟨g,hg,v 1 / v 2,ht,?_⟩⟩
  have hh := (stepSpace F.label (g.l*F.H) (F.label j)).smul_mem (v 2)⁻¹ hv
  have he' : (v 2)⁻¹ • v = axis (v 1 / v 2) := by
    conv_lhs => rhs;rw [hp.axis]
    rw [smul_smul,inv_mul_cancel₀ hp.2.1,one_smul]
  rw [he',hj] at hh
  obtain ⟨u,hu,hu'⟩ := hh
  exact ⟨u,fun k hk => hu k (fun h' => hk (le_antisymm (F.shape.hi k) h')),hu'⟩

namespace EllipticLift
variable (D : EllipticLift F)

abbrev elliptic : WeightedVariation base.M 1 :=
  ⟨2,constantVariation base.M 1 UpperCharts.label UpperCharts.form (UpperCharts.splitting D.τ)
    (UpperCharts.polarized D.pos),rfl⟩

theorem representation : D.elliptic.V.LocalHodgeRepresentation F.system.V := by
  apply D.elliptic.V.representation_endomorphisms.trans
  apply Variation.LocalTensorSubquotient.representation
  intro x
  refine ⟨x,x,2*2,TensorExpr.standard,embedding D.e,base.M.near_of_forall x fun y => ?_⟩
  exact ⟨mem_univ y,mem_univ y,fun _ hz => D.split.intertwines F.polarized F.shape D.pos D.top hz⟩

end EllipticLift

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
