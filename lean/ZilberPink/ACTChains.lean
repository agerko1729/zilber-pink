import ZilberPink.ACTCyclic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# A basis of nilpotent chains over the ground field

Remove a longest chain and recurse on the dimension.
The count of chain vectors agrees with the dimension.
-/

namespace ZilberPink.Coordinates.Chains

open Module

variable {K : Type} [Field K] {r k : ℕ} (A : Matrix (Fin r) (Fin r) K)

def vectors (l : Fin k → ℕ) (v : Fin k → Fin r → K) (s : Σ i, Fin (l i + 1)) : Fin r → K :=
  (A^s.2.val).mulVec (v s.1)

private theorem span_cons (l : Fin k → ℕ) (v : Fin k → Fin r → K) (m : ℕ) (w : Fin r → K) :
    Submodule.span K (Set.range (vectors A l v)) ⊔
      Submodule.span K (Set.range (fun j : Fin (m+1) => (A^j.val).mulVec w)) ≤
      Submodule.span K (Set.range (vectors A (Fin.cons m l) (Fin.cons w v))) := by
  apply sup_le
  · apply Submodule.span_mono
    rintro _ ⟨⟨i,j⟩,rfl⟩
    refine ⟨⟨i.succ,⟨j.val,?_⟩⟩,?_⟩
    · simpa only [Fin.cons_succ] using j.isLt
    · simp only [vectors,Fin.cons_succ]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  refine ⟨⟨0,⟨j.val,?_⟩⟩,?_⟩
  · simpa only [Fin.cons_zero] using j.isLt
  · simp only [vectors,Fin.cons_zero]

theorem exists_chains (hn : IsNilpotent A) (W : Submodule K (Fin r → K))
    (hs : ∀ x ∈ W, A.mulVec x ∈ W) :
    ∃ (k : ℕ) (l : Fin k → ℕ) (v : Fin k → Fin r → K),
      (∀ i, (A^(l i+1)).mulVec (v i) = 0) ∧
      (∑ i, (l i + 1)) = finrank K W ∧ W ≤ Submodule.span K (Set.range (vectors A l v)) := by
  classical
  generalize he : finrank K W = n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hW : W = ⊥
    · refine ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_,by rw [hW]; exact bot_le⟩
      rw [← he,hW,finrank_bot,Finset.univ_eq_empty,Finset.sum_empty]
    obtain ⟨m,w,U,hw,hu,hdim,hspan⟩ := split A hn hW hs
    obtain ⟨k,l,v,hv,hc,hV⟩ := ih (finrank K U) (by omega) U hu rfl
    refine ⟨k+1,Fin.cons m l,Fin.cons w v,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ,hw,hv]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hc,hdim,he]
    exact hspan.trans ((sup_le_sup_right hV _).trans (span_cons A l v m w))

end ZilberPink.Coordinates.Chains
