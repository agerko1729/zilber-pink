import ZilberPink.Filtered
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Splitting off a longest nilpotent chain

Testing one coordinate along successive powers of the matrix
gives a triangular nonsingular matrix on the reversed chain.
The common kernel of these tests in the invariant space is
invariant and has complementary dimension.
-/

namespace ZilberPink.Coordinates.Chains

open Module

variable {K : Type} [Field K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    {W : Submodule K (Fin r → K)}

private theorem stable_pow (hs : ∀ x ∈ W, A.mulVec x ∈ W) {x} (hx : x ∈ W) (j : ℕ) :
    (A^j).mulVec x ∈ W := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec]
    exact hs _ ih

private theorem killed {v : Fin r → K} {a b : ℕ} (hv : (A^a).mulVec v = 0) (hab : a ≤ b) :
    (A^b).mulVec v = 0 := by
  rw [← Nat.sub_add_cancel hab,pow_add,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

private theorem longest (hn : IsNilpotent A) (hw : W ≠ ⊥) :
    ∃ (m : ℕ) (v : Fin r → K) (i : Fin r),
      v ∈ W ∧ (A^m).mulVec v i ≠ 0 ∧ ∀ x ∈ W, (A^(m+1)).mulVec x = 0 := by
  classical
  have hex : ∃ n, ∀ x ∈ W, (A^n).mulVec x = 0 := by
    obtain ⟨n,hn⟩ := hn
    exact ⟨n,by simp [hn]⟩
  obtain ⟨x,hx,hx'⟩ := W.ne_bot_iff.mp hw
  have hne : Nat.find hex ≠ 0 := by
    intro he
    have h := Nat.find_spec hex x hx
    simp [he,hx'] at h
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hh := Nat.find_min hex (m := m) (by omega)
  push Not at hh
  obtain ⟨v,hv,hv'⟩ := hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
  refine ⟨m,v,i,hv,hi,?_⟩
  simpa only [hm,Nat.succ_eq_add_one] using Nat.find_spec hex

theorem split (hn : IsNilpotent A) (hw : W ≠ ⊥) (hs : ∀ x ∈ W, A.mulVec x ∈ W) :
    ∃ (m : ℕ) (v : Fin r → K) (U : Submodule K (Fin r → K)),
      (A^(m+1)).mulVec v = 0 ∧ (∀ x ∈ U, A.mulVec x ∈ U) ∧
      (m+1) + finrank K U = finrank K W ∧
      W ≤ U ⊔ Submodule.span K (Set.range (fun j : Fin (m+1) => (A^j.val).mulVec v)) := by
  classical
  obtain ⟨m,v,i,hv,hi,hk⟩ := longest A hn hw
  let X := Submodule.span K (Set.range (fun j : Fin (m+1) => (A^j.val).mulVec v))
  let Y := LinearMap.pi fun j : Fin (m+1) => (LinearMap.proj i).comp (A^j.val).mulVecLin
  let B : Matrix (Fin (m+1)) (Fin (m+1)) K := fun a b => Y ((A^(m-b.val)).mulVec v) a
  have he (a b) : B a b = (A^(a.val + (m-b.val))).mulVec v i := by
    change (A^a.val).mulVec ((A^(m-b.val)).mulVec v) i = _
    rw [Matrix.mulVec_mulVec,pow_add]
  have ht : B.BlockTriangular id := by
    intro a b hab
    have hh : b.val < a.val := hab
    rw [he,killed A (hk v hv) (by omega),Pi.zero_apply]
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular ht,Finset.prod_ne_zero_iff]
    intro a _
    rw [he,show a.val + (m-a.val) = m by have := a.isLt; omega]
    exact hi
  have htop : X.map Y = ⊤ := by
    have hb : B.mulVecLin.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro x
      refine ⟨B⁻¹.mulVec x,?_⟩
      change B.mulVec (B⁻¹.mulVec x) = x
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
    apply top_unique
    rw [← hb,Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨⟨m-b.val,by omega⟩,rfl⟩,rfl⟩
  have hX : X ≤ W := Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact stable_pow A hs hv a.val)
  let U := W ⊓ Y.ker
  have hdim : (m+1) + finrank K U = finrank K W := by
    have hh := Filtered.map_add_kernel Y W
    have hW : W.map Y = ⊤ := top_unique (htop ▸ Submodule.map_mono hX)
    rw [hW,finrank_top] at hh
    simpa [U] using hh
  refine ⟨m,v,U,hk v hv,?_,hdim,?_⟩
  · intro x hx
    refine ⟨hs _ hx.1,?_⟩
    change Y (A.mulVec x) = 0
    funext j
    change (A^j.val).mulVec (A.mulVec x) i = 0
    rw [Matrix.mulVec_mulVec,← pow_succ]
    by_cases hh : j.val+1 < m+1
    · exact congrFun (show Y x = 0 from hx.2) ⟨j.val+1,hh⟩
    rw [killed A (hk x hx.1) (by omega),Pi.zero_apply]
  intro x hx
  have hmem : Y x ∈ X.map Y := by rw [htop]; exact Submodule.mem_top
  obtain ⟨z,hz,hz'⟩ := hmem
  have hu : x-z ∈ U := ⟨W.sub_mem hx (hX hz),by simp [LinearMap.mem_ker,hz']⟩
  exact Submodule.mem_sup.mpr ⟨x-z,hu,z,hz,sub_add_cancel _ _⟩

end ZilberPink.Coordinates.Chains
