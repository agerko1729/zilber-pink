import ZilberPink.GroupRigidityBracket
import ZilberPink.AANLoopChange

/-! The moving monodromy representation has no nonzero fixed vector in any fiber. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
open Arithmetic

theorem monodromy_preserves_bracket (x : X) :
    D.moving.variation.algebraicMonodromy x ⊆ D.E.bracketGroup := by
  apply matrixClosure_le _ D.E.rational_bracketGroup
  rintro _ ⟨γ,rfl⟩
  exact ⟨(D.moving.variation.transportChange γ).det_left_ne_zero,D.transport_preserves_bracket γ⟩

private theorem fixed_base (v : Vec D.s)
    (h : ∀ e ∈ D.moving.variation.monodromyGroup z, e.l.mulVec v = v) : v = 0 := by
  let W := D.moving.variation
  let L := D.E.adjointMap ℂ v
  let U := Submodule.span ℂ (RationalChange.l '' (W.monodromyGroup z : Set (RationalChange D.s)))
  have ht : W.algebraicMonodromy z ⊆ (U : Set (Mat D.s)) :=
    fun _ h => MatrixWords.affine_mem_span h.2
  have hc (y : Vec D.s) : Commute (D.E.adjointMap ℂ y) L := by
    refine commutes_on_span L ?_ (lie_subset_submodule ht (D.adjointMap_mem_monodromyLie y))
    rintro _ ⟨e,he,rfl⟩
    have hh := adjoint_conjugate D.E (monodromy_preserves_bracket D z (mem_matrixClosure _ he)) v
    rw [h e he] at hh
    change e.l * D.E.adjointMap ℂ v = D.E.adjointMap ℂ v * e.l
    nth_rw 2 [hh]
    rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr e.det_left_ne_zero),mul_one]
  apply D.adjointMap_injective ℂ
  rw [map_zero]
  refine Matrix.ext_iff_mulVec.mpr fun y => ?_
  rw [zero_mulVec,D.E.adjoint_mulVec]
  apply D.adjointMap_injective ℂ
  rw [D.E.adjoint_br ℂ D.moving_br_matrix,map_zero,(hc y).eq,sub_self]

theorem fixed_zero (x : X) (v : Vec D.s)
    (h : ∀ e ∈ D.moving.variation.monodromyGroup x, e.l.mulVec v = v) : v = 0 := by
  let W := D.moving.variation
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point z) (M.point x)
  let b := W.transportChange γ
  have hh : b.v.mulVec v = 0 := by
    apply fixed_base D
    rintro e ⟨δ,rfl⟩
    have ht : b * W.transportChange δ * b⁻¹ ∈ W.monodromyGroup x := by
      refine ⟨γ.symm.trans (δ.trans γ),?_⟩
      rw [W.transportChange_trans_mul,W.transportChange_trans_mul,W.transportChange_symm]
    have he := h _ ht
    change (b.l * (W.transportChange δ).l * b.v).mulVec v = v at he
    rw [←mulVec_mulVec,←mulVec_mulVec] at he
    have hv := congrArg b.v.mulVec he
    rwa [mulVec_mulVec,b.vl,one_mulVec] at hv
  have hv := congrArg b.l.mulVec hh
  rwa [mulVec_mulVec,b.lv,one_mulVec,mulVec_zero] at hv

end
end ZilberPink.GroupRigidity
