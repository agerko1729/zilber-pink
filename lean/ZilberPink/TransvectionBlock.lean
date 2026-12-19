import ZilberPink.MXBlock
import ZilberPink.WeilTransport

/-!
# Lie directions supported in the blocks of a direct sum
-/

namespace ZilberPink.Coordinates.Transvection

open HodgeSum Module Function
noncomputable section
variable {r s : ℕ}

def blocks (r s : ℕ) : Mat r × Mat s →ₗ[ℂ] Mat (r+s) where
  toFun X := block X.1 X.2
  map_add' X Y := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  map_smul' c X := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem injective_blocks : Injective (blocks r s) := by
  intro X Y h
  change block X.1 X.2 = block Y.1 Y.2 at h
  exact Prod.ext (by simpa using congrArg firstMat h) (by simpa using congrArg secondMat h)

theorem block_zero : block (0 : Mat r) (0 : Mat s) = 0 := (blocks r s).map_zero

theorem transpose_blocks (A : Mat r) (B : Mat s) :
    (block A B).transpose = block A.transpose B.transpose := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem star_blocks (A : Mat r) (B : Mat s) :
    (block A B).conjTranspose = block A.conjTranspose B.conjTranspose := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

def traceless (r : ℕ) : Submodule ℂ (Mat r) := (Matrix.traceLinearMap (Fin r) ℂ ℂ).ker

theorem bracket_traceless (A B : Mat r) : A*B - B*A ∈ traceless r := by
  change (A*B-B*A).trace = 0
  rw [Matrix.trace_sub,Matrix.trace_mul_comm A,sub_self]

theorem finrank_two : finrank ℂ (traceless 2) = 3 := by
  let L := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  have hi : Surjective L := by
    intro c
    refine ⟨(c/2) • 1,?_⟩
    change ((c/2) • (1 : Mat 2)).trace = c
    simp
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hi,finrank_top,finrank_self] at he
  have hd : finrank ℂ (Mat 2) = 4 := by simp [Mat,finrank_matrix]
  change 1 + finrank ℂ (traceless 2) = finrank ℂ (Mat 2) at he
  omega

def traceBlocks (r s : ℕ) : Submodule ℂ (Mat (r+s)) :=
  ((blocks r s).comp ((traceless r).subtype.prodMap (traceless s).subtype)).range

theorem mem_traceBlocks {A : Mat r} {B : Mat s} :
    block A B ∈ traceBlocks r s ↔ A ∈ traceless r ∧ B ∈ traceless s := by
  constructor
  · rintro ⟨⟨X,Y⟩,he⟩
    have h : (X.val,Y.val) = (A,B) := injective_blocks he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨X.property,Y.property⟩
  rintro ⟨ha,hb⟩
  exact ⟨(⟨A,ha⟩,⟨B,hb⟩),rfl⟩

theorem finrank_traceBlocks : finrank ℂ (traceBlocks 2 2) = 6 := by
  let f := (blocks 2 2).comp ((traceless 2).subtype.prodMap (traceless 2).subtype)
  have hi : Injective f := by
    intro X Y h
    have he : (X.1.val,X.2.val) = (Y.1.val,Y.2.val) := injective_blocks h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  change finrank ℂ f.range = 6
  rw [LinearMap.finrank_range_of_inj hi,finrank_prod,finrank_two]

end
end ZilberPink.Coordinates.Transvection
