import ZilberPink.YUSpan

/-!
# Conjugating the kernel translations

Conjugation acts on each column by the kernel
representation when the quotient is fixed. A simple
kernel and separation of quotient vectors by the
realized translations then give all shears.
-/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords
open scoped Pointwise

variable {m q : ℕ} (π : Vec m →ₗ[ℂ] Vec q) (S : Set (Mat m))

def realized : Set (Fin q → π.ker) :=
  {x | LinearMap.toMatrix' (shear π (translation π x)) ∈ affine S ∧
       LinearMap.toMatrix' (shear π (-translation π x)) ∈ affine S}

variable (R : Type*) [Ring R] [Algebra ℂ R] [Module R π.ker] [IsScalarTower ℂ R π.ker]

def kernelActions : Set R :=
  {r | ∃ A ∈ affine S, ∃ B ∈ affine S, A * B = 1 ∧
    (∀ v, π (B.mulVec v) = π v) ∧ ∀ x : π.ker, (r • x).val = A.mulVec x.val}

variable {π S R}

omit [Algebra ℂ R] [IsScalarTower ℂ R π.ker] in
theorem smul_mem_realized (hm : S * S ⊆ S) {r : R} (hr : r ∈ kernelActions π S R)
    {x : Fin q → π.ker} (hx : x ∈ realized π S) : r • x ∈ realized π S := by
  obtain ⟨A,hA,B,hB,hab,hb,ha⟩ := hr
  have hh (v : Vec q) : translation π (r • x) v = A.mulVec (translation π x v) := by
    change (∑ i, v i • (r • x i).val) = A.mulVec (∑ i, v i • (x i).val)
    simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,ha]
  have ht (u v : Vec q →ₗ[ℂ] Vec m) (he : ∀ t, v t = A.mulVec (u t))
      (hu : LinearMap.toMatrix' (shear π u) ∈ affine S) : LinearMap.toMatrix' (shear π v) ∈ affine S := by
    have h : LinearMap.toMatrix' (shear π v) = A * LinearMap.toMatrix' (shear π u) * B := by
      refine Matrix.ext_iff_mulVec.mpr fun t => ?_
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
        shear_apply,shear_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec,hab,Matrix.one_mulVec,hb,he]
    rw [h]
    exact affine_mono hm (mul_mem_affine (affine_mono hm (mul_mem_affine hA hu)) hB)
  refine ⟨ht _ _ hh hx.1,ht _ _ ?_ hx.2⟩
  intro v
  rw [LinearMap.neg_apply,LinearMap.neg_apply,Matrix.mulVec_neg,hh]

theorem hasShears_of_simple_kernel [IsSimpleModule R π.ker] (h₁ : 1 ∈ S) (hm : S * S ⊆ S)
    (hR : Submodule.span ℂ (kernelActions π S R) = ⊤)
    (hs : ∀ v : Vec q, (∀ x ∈ realized π S, translation π x v = 0) → v = 0) : HasShears π S := by
  refine hasShears_of_simple_span π h₁ hm (realized π S) (fun _ h => h) (R := R) ?_ hs
  intro r x hx
  have hr : r ∈ Submodule.span ℂ (kernelActions π S R) := by rw [hR]; trivial
  let U := Submodule.span ℂ (realized π S)
  induction hr using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (smul_mem_realized hm ha hx)
  | zero => rw [zero_smul]; exact U.zero_mem
  | add _ _ _ _ hu hv => rw [add_smul]; exact U.add_mem hu hv
  | smul c _ _ hu => rw [smul_assoc]; exact U.smul_mem c hu

end ZilberPink.PairedFlags
