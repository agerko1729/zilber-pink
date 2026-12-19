import ZilberPink.MTBlock

/-!
# Tensoring a frame with a rank-two frame
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum

noncomputable section

variable {r : ℕ}

section

variable {K : Type*} (A B C D : Matrix (Fin r) (Fin r) K)

def boxes : Matrix (Fin (r+r)) (Fin (r+r)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

@[simp] theorem boxes_ll (i j : Fin r) : boxes A B C D (Fin.castAdd r i) (Fin.castAdd r j) = A i j := by
  simp [-Fin.natAdd_eq_addNat,boxes,Matrix.reindex_apply]

@[simp] theorem boxes_lr (i j : Fin r) : boxes A B C D (Fin.castAdd r i) (Fin.natAdd r j) = B i j := by
  simp [-Fin.natAdd_eq_addNat,boxes,Matrix.reindex_apply]

@[simp] theorem boxes_rl (i j : Fin r) : boxes A B C D (Fin.natAdd r i) (Fin.castAdd r j) = C i j := by
  simp [-Fin.natAdd_eq_addNat,boxes,Matrix.reindex_apply]

@[simp] theorem boxes_rr (i j : Fin r) : boxes A B C D (Fin.natAdd r i) (Fin.natAdd r j) = D i j := by
  simp [-Fin.natAdd_eq_addNat,boxes,Matrix.reindex_apply]

variable [CommRing K]

theorem boxes_mul (E F G H : Matrix (Fin r) (Fin r) K) :
    boxes A B C D * boxes E F G H = boxes (A*E+B*G) (A*F+B*H) (C*E+D*G) (C*F+D*H) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat,Matrix.mul_apply,Fin.sum_univ_add]

end

variable (A B C D : Mat r) (v u : Vec (r+r))

@[simp] theorem boxes_left : left ((boxes A B C D).mulVec v) = A.mulVec (left v) + B.mulVec (right v) := by
  ext i
  simp [-Fin.natAdd_eq_addNat,left,right,mulVec,dotProduct,Fin.sum_univ_add]

@[simp] theorem boxes_right : right ((boxes A B C D).mulVec v) = C.mulVec (left v) + D.mulVec (right v) := by
  ext i
  simp [-Fin.natAdd_eq_addNat,left,right,mulVec,dotProduct,Fin.sum_univ_add]

def polar (Q : Matrix (Fin r) (Fin r) ℚ) := boxes 0 Q (-Q) 0

theorem polar_pair (Q : Matrix (Fin r) (Fin r) ℚ) :
    pairing (polar Q) v u = pairing Q (left v) (right u) - pairing Q (right v) (left u) := by
  simp [-Fin.natAdd_eq_addNat,polar,pairing,Fin.sum_univ_add,left,right,sub_eq_add_neg]

theorem polar_det {Q : Matrix (Fin r) (Fin r) ℚ} (h : Q.det ≠ 0) : (polar Q).det ≠ 0 := by
  have he : polar Q * boxes 0 (-Q⁻¹) Q⁻¹ 0 = 1 := by
    rw [polar,boxes_mul]
    simp only [zero_mul,mul_zero,zero_add,add_zero,neg_mul_neg,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
    exact block_one
  have ht := congrArg Matrix.det he
  rw [det_mul,det_one] at ht
  exact left_ne_zero_of_mul_eq_one ht

def double (z c d : ℂ) (A : Mat r) : Mat (r+r) := boxes A (c • A) (z • A) (d • A)

def mix (z c d : ℂ) (x y : Vec r) : Vec (r+r) := Fin.append (x + c • y) (z • x + d • y)

theorem double_apply (z c d : ℂ) :
    (double z c d A).mulVec v = mix z c d (A.mulVec (left v)) (A.mulVec (right v)) := by
  apply ext_vec <;> simp [-Fin.natAdd_eq_addNat,double,mix,smul_mulVec]

theorem double_det {A : Mat r} (hA : A.det ≠ 0) {z c d : ℂ} (hd : d-z*c ≠ 0) :
    (double z c d A).det ≠ 0 := by
  refine ((isUnit_iff_isUnit_det _).mp ?_).ne_zero
  apply mulVec_injective_iff_isUnit.mp
  have hi : Function.Injective A.mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  intro u v h
  rw [double_apply,double_apply] at h
  have h₁ := congrArg left h
  have h₂ := congrArg right h
  simp only [mix,left_append] at h₁
  simp only [mix,right_append] at h₂
  have hr : right u = right v := by
    apply hi
    apply smul_right_injective _ hd
    dsimp only
    rw [show (d-z*c) • A.mulVec (right u) = z • A.mulVec (left u) + d • A.mulVec (right u) -
      z • (A.mulVec (left u) + c • A.mulVec (right u)) by module,h₁,h₂]
    module
  rw [hr] at h₁
  exact ext_vec (hi (add_right_cancel h₁)) hr

def label (a : Fin r → ℤ) := Fin.append (fun i => a i + 1) a

theorem mem_double (a : Fin r → ℤ) (P : ℤ → Prop) (z c d : ℂ) :
    v ∈ columnSpace (double z c d A) {i | P (label a i)} ↔
      ∃ x ∈ columnSpace A {i | P (a i + 1)}, ∃ y ∈ columnSpace A {i | P (a i)}, mix z c d x y = v := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨left t,fun i hi => ht _ (by simpa [-Fin.natAdd_eq_addNat,label] using hi),rfl⟩,
      _,⟨right t,fun i hi => ht _ (by simpa [-Fin.natAdd_eq_addNat,label] using hi),rfl⟩,(double_apply ..).symm⟩
  rintro ⟨_,⟨s,hs,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩
  refine ⟨Fin.append s t,fun i => ?_,by rw [double_apply,left_append,right_append]⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [-Fin.natAdd_eq_addNat,label] using hs j
  · simpa [-Fin.natAdd_eq_addNat,label] using ht j

theorem piece_double (a : Fin r → ℤ) (p : ℤ) (z c d : ℂ) :
    v ∈ piece (label a) (double z c d A) p ↔
      ∃ x ∈ piece a A (p-1), ∃ y ∈ piece a A p, mix z c d x y = v := by
  have he : {i | a i+1 = p} = {i | a i = p-1} := Set.ext fun i => by simp only [Set.mem_setOf_eq]; omega
  simpa only [piece,he] using mem_double A v a (· = p) z c d

theorem step_double (a : Fin r → ℤ) (p : ℤ) (z c d : ℂ) :
    v ∈ step (label a) (double z c d A) p ↔
      ∃ x ∈ step a A (p-1), ∃ y ∈ step a A p, mix z c d x y = v := by
  have he : {i | p ≤ a i+1} = {i | p-1 ≤ a i} := Set.ext fun i => by simp only [Set.mem_setOf_eq]; omega
  simpa only [step,he] using mem_double A v a (p ≤ ·) z c d

end
end ZilberPink.Coordinates.WeightEstimate
