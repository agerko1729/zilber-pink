import ZilberPink.FaceGrowthFunctor
import ZilberPink.MovingTestSemicontinuity

/-! The weight filtration from a finite collection of images and kernels
of powers. This description uses only the residue in the given frame. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Module WeightEstimate
noncomputable section

variable {r : ℕ} {N M T : Mat r} {a : Fin r → ℤ}

def weight (N : Mat r) (k : ℤ) : Submodule ℂ (Vec r) :=
  ⨆ (i : Fin r) (j : Fin r) (_ : (i.val:ℤ)-2*j.val ≤ k),
    ((N^(i.val+1)).mulVecLin.ker).map (N^j.val).mulVecLin

theorem weight_mem {k : ℤ} (i j : Fin r) (h : (i.val:ℤ)-2*j.val ≤ k) {v : Vec r}
    (hv : (N^(i.val+1)).mulVec v = 0) : (N^j.val).mulVec v ∈ weight N k := by
  apply Submodule.mem_iSup_of_mem i
  apply Submodule.mem_iSup_of_mem j
  exact Submodule.mem_iSup_of_mem h ⟨v,hv,rfl⟩

theorem length_lt (D : Chains N) (i : Fin D.k) : D.l i < r := by
  have h : Fintype.card D.Index = r := by
    rw [←finrank_eq_card_basis D.B]
    simp
  have he := Fintype.card_le_of_injective (fun j : Fin (D.l i + 1) => (⟨i,j⟩ : D.Index))
    (show Function.Injective _ from by intro x y h;cases h;rfl)
  rw [h,Fintype.card_fin] at he
  omega

theorem weight_eq_level (D : Chains N) (k : ℤ) : weight N k = D.level k := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun h _ ⟨v,hv,he⟩ => ?_
    rw [←he]
    exact D.level_mono h (D.level_pow _ (D.level_of_killed hv))
  intro u hu
  rw [← D.B.sum_repr u]
  refine (weight N k).sum_mem fun s _ => ?_
  by_cases h : D.grade s ≤ k
  · apply Submodule.smul_mem
    rw [D.basis_eq]
    exact weight_mem ⟨_,length_lt D s.1⟩ ⟨s.2.val,by have := s.2.isLt;have := length_lt D s.1;omega⟩ h (D.nil _)
  rw [←Basis.coord_apply,(D.mem_level ..).mp hu _ (lt_of_not_ge h),zero_smul]
  exact (weight N k).zero_mem

theorem map_weight_le {c : ℂ} (hc : c ≠ 0) (he : T * N = c • (M * T)) (k : ℤ) :
    (weight N k).map T.mulVecLin ≤ weight M k := by
  have ht : SemiconjBy T N (c • M) := by unfold SemiconjBy;rw [he,smul_mul_assoc]
  have hh (n : ℕ) (v : Vec r) : T.mulVec ((N^n).mulVec v) = c^n • (M^n).mulVec (T.mulVec v) := by
    rw [mulVec_mulVec,(ht.pow_right n).eq,smul_pow,smul_mul_assoc,smul_mulVec,mulVec_mulVec]
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup_le fun i => iSup_le fun j => iSup_le fun h _ ⟨v,hv,he⟩ => ?_
  rw [←he]
  change T.mulVec ((N^j.val).mulVec v) ∈ weight M k
  rw [hh]
  refine (weight M k).smul_mem _ (weight_mem i j h ?_)
  have eq := hh (i.val+1) v
  change (N^(i.val+1)).mulVec v = 0 at hv
  rw [hv,mulVec_zero] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ hc)

theorem map_weight {c : ℂ} (hc : c ≠ 0) (he : T * N = c • (M * T)) (ht : T.det ≠ 0) (k : ℤ) :
    (weight N k).map T.mulVecLin = weight M k := by
  have hu := isUnit_iff_ne_zero.mpr ht
  have hh : T⁻¹ * M = c⁻¹ • (N * T⁻¹) := by
    have h := congrArg (fun A => c⁻¹ • (T⁻¹ * A * T⁻¹)) he
    simpa only [mul_smul_comm,smul_mul_assoc,inv_smul_smul₀ hc,mul_assoc,
      T.nonsing_inv_mul_cancel_left _ hu,T.mul_nonsing_inv hu,mul_one] using h.symm
  refine le_antisymm (map_weight_le hc he k) fun v hv => ?_
  exact ⟨T⁻¹.mulVec v,map_weight_le (inv_ne_zero hc) hh k ⟨v,hv,rfl⟩,
    by change T.mulVec (T⁻¹.mulVec v) = v;rw [mulVec_mulVec,T.mul_nonsing_inv hu,one_mulVec]⟩

def intersectionDim (a : Fin r → ℤ) (N B : Mat r) (p k : ℤ) : ℤ :=
  finrank ℂ ↥(stepSpace a B p ⊓ weight N k)

theorem intersectionDim_eq (D : Chains M) {c : ℂ} (hc : c ≠ 0)
    (he : T * N = c • (M * T)) (ht : T.det ≠ 0) (B : Mat r) (p k : ℤ) :
    D.stepDim a (T*B) p k = intersectionDim a N B p k := by
  have hi : Function.Injective T.mulVecLin := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  let f := LinearEquiv.ofBijective T.mulVecLin ⟨hi,LinearMap.surjective_of_injective hi⟩
  have hf : (stepSpace a B p).map f.toLinearMap = stepSpace a (T*B) p := by
    apply SetLike.coe_injective
    exact (columnSpace_mul ..).symm
  have hw : (weight N k).map f.toLinearMap = D.level k := (map_weight hc he ht k).trans (weight_eq_level D k)
  unfold Chains.stepDim intersectionDim
  rw [←hf,←hw,←Submodule.map_inf _ f.injective,f.finrank_map_eq]

end
end ZilberPink.Coordinates.BoundaryPositivity
