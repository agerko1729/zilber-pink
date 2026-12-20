import ZilberPink.SpinEllipticFrame

/-! The trace-zero pencil and the scalar line recover all elliptic endomorphisms. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function WeightedVariation
noncomputable section


open HodgeSum EndHodge
variable (e : RationalChange 3)

private def complete : Matrix (Fin (2*2)) (Fin (3+1)) ℂ :=
  fun i => Fin.append ((pencilMap * e.l) i) (fun _ => pack (1 : Mat 2) i)

private theorem complete_apply (v : Vec (3+1)) :
    (complete e).mulVec v = (pencilMap * e.l).mulVec (left v) + right v 0 • pack (1 : Mat 2) := by
  funext i
  simp only [mulVec,dotProduct,complete,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.sum_univ_one,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,left,right,Function.comp_apply]
  rw [mul_comm (pack (1 : Mat 2) i)]

private theorem complete_rat (σ : ℂ ≃+* ℂ) : (complete e).map σ = complete e := by
  have he : (pencilMap * e.l).map σ = pencilMap * e.l := (embedding e).rational_inclusion σ
  ext i j
  induction j using Fin.addCases with
  | left j => simpa only [Matrix.map_apply,complete,Fin.append_left] using congrFun (congrFun he i) j
  | right j =>
    obtain ⟨k,l,rfl⟩ := EndHodge.exists_index (r:=2) i
    simp only [Matrix.map_apply,complete,Fin.append_right,pack_index,Matrix.one_apply]
    split_ifs <;> simp

private theorem complete_surj : Surjective (complete e).mulVec := by
  intro v
  let A := unpack (r:=2) v
  let t := (A 1 1 + A 0 0) / 2
  let u : Vec 3 := ![A 0 1,A 1 1-t,-A 1 0]
  refine ⟨Fin.append (e.v.mulVec u) (fun _ => t),?_⟩
  rw [complete_apply,left_append,right_append,←mulVec_mulVec,mulVec_mulVec u,e.lv,one_mulVec,pencilMap_apply]
  rw [←pack_unpack v]
  funext i
  obtain ⟨k,l,rfl⟩ := EndHodge.exists_index (r:=2) i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pack_index]
  change pencil u k l + t * (1 : Mat 2) k l = A k l
  fin_cases k <;> fin_cases l <;> simp [pencil,u,t]
  ring

private def fullPencil : RationalSubquotient (3+1) (2*2) where
  m := 3+1
  inclusion := 1
  projection := complete e
  inj := by intro u v h;simpa using h
  surj := complete_surj e
  rational_inclusion σ := by simp
  rational_projection := complete_rat e

private theorem complete_intertwines {S : Mat 2} (hs : S.det ≠ 0) {T : Mat 3}
    (h : (embedding e).Intertwines (action S) T) : (fullPencil e).Intertwines (block T 1) (action S) := by
  change ∃ C : Mat 3, action S * (pencilMap * e.l) = (pencilMap * e.l) * C ∧ 1*C = T*1 at h
  obtain ⟨C,hC,ht⟩ := h
  rw [one_mul,mul_one] at ht
  subst C
  have hi : (action S).mulVec (pack (1 : Mat 2)) = pack (1 : Mat 2) := by
    rw [←pack_unpack ((action S).mulVec _),action,unpack_mulVec,unpack_pack,mul_one,
      mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs)]
  let J := block T (1 : Mat 1)
  change ∃ C : Mat (3+1), J * 1 = 1 * C ∧ complete e * C = action S * complete e
  refine ⟨J,(Matrix.mul_one J).trans (Matrix.one_mul J).symm,?_⟩
  unfold J
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec,←mulVec_mulVec,complete_apply,complete_apply,left_mulVec,right_mulVec,one_mulVec,
    mulVec_add,mulVec_smul,hi,mulVec_mulVec,mulVec_mulVec,hC]

theorem EllipticLift.representation_end {F : Frame} (D : EllipticLift F) :
    F.system.V.LocalHodgeRepresentation D.elliptic.V.endomorphisms := by
  apply Variation.LocalTensorSubquotient.representation
  intro x
  refine ⟨x,x,3+1,TensorExpr.plus .standard (.trivial 1),fullPencil D.e,base.M.near_of_forall x fun y => ?_⟩
  refine ⟨mem_univ y,mem_univ y,fun z hz => ?_⟩
  let b := UpperCharts.polarized D.pos
  have h := D.split.intertwines F.polarized F.shape D.pos D.top hz
  change (fullPencil D.e).Intertwines (block (torusOperator 0 F.label F.H z) 1)
    (torusOperator 0 (EndHodge.label UpperCharts.label) (action (UpperCharts.splitting D.τ)) z)
  rw [←action_torusOperator 1 UpperCharts.label b.basis hz] at h ⊢
  exact complete_intertwines _ (torus_invertible _ _ _ b.basis (torusOperator_mem _ _ _ b.basis hz)) h

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
