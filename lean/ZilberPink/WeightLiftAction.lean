import ZilberPink.HodgeProductMatrix
import ZilberPink.MXRank

/-!
# The joint action on a tensor product and the second factor

This action is regular on the joint group for two pure structures,
irrespective of their weights. Its derivative there is the sum
of the actions on the two tensor slots.
-/

namespace ZilberPink.Coordinates.HodgeProduct

noncomputable section
open Segre
variable {r s : ℕ}

open HodgeSum
open scoped Matrix.Norms.Elementwise

def pairAction (T : Mat (r+s)) : Mat (r*s+s) := block (box (firstMat T) (secondMat T)) (secondMat T)

@[simp] theorem pairAction_block (A : Mat r) (B : Mat s) :
    pairAction (block A B) = block (box A B) B := by simp [pairAction]

theorem pairAction_regular {u v : ℕ} (L : JointFrame r u) (R : JointFrame s v) :
    RegularHom (torusHull (L.plus R).torus) (pairAction (r:=r) (s:=s)) where
  regular i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp only [pairAction,block_ll]
      exact (FrameRegular.entry _ _).mul (FrameRegular.entry _ _)
    · simp only [pairAction,block_lr]
      exact FrameRegular.const 0
    · simp only [pairAction,block_rl]
      exact FrameRegular.const 0
    · simp only [pairAction,block_rr]
      exact FrameRegular.entry _ _
  one := by rw [← block_one (r:=r) (s:=s) (R:=ℂ),pairAction_block,box_one,block_one]
  mul A hA B hB := by
    obtain ⟨C,_,D,_,rfl⟩ := ((L.plus R).hull_le hA).2
    obtain ⟨E,_,F,_,rfl⟩ := ((L.plus R).hull_le hB).2
    simp only [block_mul,pairAction_block,box_mul]
  map σ A hA := by
    obtain ⟨C,_,D,_,rfl⟩ := ((L.plus R).hull_le hA).2
    change pairAction ((block C D).map σ.toRingHom) = (pairAction (block C D)).map σ.toRingHom
    rw [block_map,pairAction_block,pairAction_block,block_map,box_map]

def pairDifferential (A : Mat r) (B : Mat s) : Mat (r*s+s) :=
  block (box A 1 + box 1 B) B

private theorem entry_derivative {F : Mat r → Mat s} (h : DifferentiableAt ℂ F 1) (X : Mat r) (i j : Fin s) :
    fderiv ℂ F 1 X i j = fderiv ℂ (fun T => F T i j) 1 X := by
  let e := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact (DFunLike.congr_fun (e.hasFDerivAt.comp _ h.hasFDerivAt).fderiv X).symm

private theorem deriv_entry (X : Mat r) (i j : Fin r) :
    fderiv ℂ (fun T : Mat r => T i j) 1 X = X i j :=
  DFunLike.congr_fun (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).fderiv X

theorem pairAction_derivative {u v : ℕ} (L : JointFrame r u) (R : JointFrame s v) (A : Mat r) (B : Mat s) :
    fderiv ℂ pairAction 1 (block A B) = pairDifferential A B := by
  have h := ((pairAction_regular L R).analyticAt (A:=1) (by simp)).differentiableAt
  have h₁ (i j : Fin (r+s)) : DifferentiableAt ℂ (fun T : Mat (r+s) => T i j) 1 :=
    ((FrameRegular.entry i j).analyticAt (by simp)).differentiableAt
  ext i j
  rw [entry_derivative h]
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rename_i x y
    obtain ⟨i,j,rfl⟩ := exists_index x
    obtain ⟨k,l,rfl⟩ := exists_index y
    simp only [pairAction,pairDifferential,block_ll,Matrix.add_apply,box_index,
      firstMat,secondMat,Matrix.submatrix_apply]
    refine (DFunLike.congr_fun (fderiv_fun_mul (h₁ (Fin.castAdd s i) (Fin.castAdd s k)) (h₁ (Fin.natAdd r j) (Fin.natAdd r l))) (block A B)).trans ?_
    let u := (1 : Mat (r+s)) (Fin.castAdd s i) (Fin.castAdd s k)
    let v := (1 : Mat (r+s)) (Fin.natAdd r j) (Fin.natAdd r l)
    refine (congrArg₂ (fun x y : ℂ => u*x + v*y)
      (deriv_entry (block A B) (Fin.natAdd r j) (Fin.natAdd r l))
      (deriv_entry (block A B) (Fin.castAdd s i) (Fin.castAdd s k))).trans ?_
    simp only [u,v,← block_one (r:=r) (s:=s) (R:=ℂ),block_ll,block_rr]
    ring
  · simp [pairAction,pairDifferential]
  · simp [pairAction,pairDifferential]
  · simp only [pairAction,pairDifferential,block_rr,secondMat,Matrix.submatrix_apply,deriv_entry]

end
end ZilberPink.Coordinates.HodgeProduct
