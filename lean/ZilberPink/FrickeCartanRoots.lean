import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Counting pairs of opposite roots in a reduced root system
-/

namespace ZilberPink.Fuchsian.FrickeCartan

open Module Set
noncomputable section

variable {I M N : Type*} [Fintype I]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup N] [Module ℂ N]

theorem root_count (P : RootPairing I ℂ M N) [P.IsRootSystem] [P.IsReduced] :
    ∃ t : ℕ, Fintype.card I = 2*t ∧ finrank ℂ M ≤ t ∧ (finrank ℂ M ≤ 1 → t ≤ 1) := by
  classical
  let n : I → I := fun i => P.reflectionPerm i i
  have he (i) : P.root (n i) = - P.root i := by simp [n]
  have hf : Function.Involutive n := fun i => P.root.injective (by rw [he,he,neg_neg])
  have hn (i) : i ≠ n i := P.ne_neg i
  let u := Fintype.equivFin I
  let S := Finset.univ.filter (fun i => u i < u (n i))
  have hs (i) : i ∈ S ↔ u i < u (n i) := by simp [S]
  have hp (i) : n i ∈ S ↔ i ∉ S := by
    rw [hs,hs,hf,not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (u.injective.ne (hn i).symm)⟩
  have hu : S ∪ S.image n = Finset.univ := by
    ext i
    rw [Finset.mem_union,Finset.mem_image,iff_true_intro (Finset.mem_univ _),iff_true]
    by_cases h : i ∈ S
    · exact Or.inl h
    exact Or.inr ⟨n i,(hp i).mpr h,hf i⟩
  have hd : Disjoint S (S.image n) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,ht,rfl⟩ := Finset.mem_image.mp hj
    exact (hp j).mp hi ht
  refine ⟨S.card,?_,?_,?_⟩
  · rw [← Finset.card_univ,← hu,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hf.injective,two_mul]
  · let v : S → M := fun i => P.root i.val
    have hv : Submodule.span ℂ (range v) = ⊤ := by
      rw [eq_top_iff,← RootPairing.IsRootSystem.span_root_eq_top (P:=P),Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      by_cases h : i ∈ S
      · exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
      have hz : P.root (n i) ∈ Submodule.span ℂ (range v) :=
        Submodule.subset_span ⟨⟨n i,(hp i).mpr h⟩,rfl⟩
      rw [he,Submodule.neg_mem_iff] at hz
      exact hz
    simpa only [Fintype.card_coe] using finrank_le_of_span_eq_top hv
  intro hr
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hne : P.root i ≠ - P.root j := by
    rw [← he]
    exact P.root.injective.ne (by rintro rfl;exact (hp j).mp hi hj)
  have h := (RootPairing.IsReduced.linearIndependent P hij hne).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  omega

end
end ZilberPink.Fuchsian.FrickeCartan
