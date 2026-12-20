import ZilberPink.FrickeCartanDimension
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# A simple complex Lie algebra of dimension below eight has dimension at most three
-/

namespace ZilberPink.Fuchsian.FrickeIdeal

open Module Set LieAlgebra LieAlgebra.IsKilling
noncomputable section

private theorem pair_preserved {I : Type*} [Fintype I] (h : Fintype.card I ≤ 4)
    (n : I → I) (hn : Function.Involutive n) (hf : ∀ i, i ≠ n i)
    (e : Equiv.Perm I) {i : I} (hi : e i = n i) (hi' : e (n i) = i) (j : I) :
    e j = j ∨ e j = n j := by
  classical
  by_cases ha : j = i
  · subst j; exact Or.inr hi
  by_cases hb : j = n i
  · subst j; exact Or.inr (hi'.trans (hn i).symm)
  have hu : i ≠ n j := by rintro rfl; exact hb (hn j).symm
  have hv : n i ≠ n j := hn.injective.ne (Ne.symm ha)
  let S : Finset I := {i,n i,j,n j}
  have hs : S.card = 4 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp [hf i,Ne.symm ha,hu]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hb,hv]),Finset.card_pair (hf j)]
  have he : S = Finset.univ := Finset.eq_univ_of_card S (by have := Finset.card_le_univ S;omega)
  have hj : e j ∈ S := he.symm ▸ Finset.mem_univ _
  rcases (show e j = i ∨ e j = n i ∨ e j = j ∨ e j = n j by simpa [S] using hj) with hk|hk|hk
  · exact (hb (e.injective (hk.trans hi'.symm))).elim
  · exact (ha (e.injective (hk.trans hi.symm))).elim
  exact hk

theorem rank_one {I M N : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing I ℂ M N) [P.IsIrreducible] (j : I)
    (h : Fintype.card I ≤ 4) : finrank ℂ M = 1 := by
  let n : I → I := fun i => P.reflectionPerm i i
  have he (i) : P.root (n i) = -P.root i := by simp [n]
  have hn : Function.Involutive n := fun i => P.root.injective (by rw [he,he,neg_neg])
  let W := Submodule.span ℂ {P.root j}
  have hw : P.root j ∈ W := Submodule.subset_span (mem_singleton _)
  have hu : W = ⊤ := by
    apply RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection (P:=P)
    · intro i
      change W ≤ W.comap (P.reflection i).toLinearMap
      rw [show W = Submodule.span ℂ {P.root j} from rfl,Submodule.span_singleton_le_iff_mem]
      change P.reflection i (P.root j) ∈ W
      rw [← P.root_reflectionPerm]
      rcases pair_preserved h n hn (fun i => P.ne_neg i) (P.reflectionPerm i) rfl (P.reflectionPerm_self i i) j with ht|ht
      · rw [ht];exact hw
      rw [ht,he];exact W.neg_mem hw
    intro hh
    exact P.ne_zero j ((Submodule.mem_bot ℂ).mp (hh ▸ hw))
  rw [← finrank_top ℂ M,← hu]
  exact finrank_span_singleton (P.ne_zero j)

theorem simple_dimension (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
    (h : finrank ℂ L ≤ 7) : finrank ℂ L ≤ 3 := by
  rcases FrickeCartan.dimensions L with h'|h'|h'
  · exact h'
  · obtain ⟨x,hx⟩ := exists_isCartanSubalgebra_engel ℂ L
    let H := LieSubalgebra.engel ℂ x
    letI : H.IsCartanSubalgebra := hx
    obtain ⟨t,ht,hk,hu⟩ := FrickeCartan.root_count (rootSystem H)
    rw [Subspace.dual_finrank_eq] at hk hu
    have he := FrickeCartan.dimension_eq_roots H
    rw [← Fintype.card_coe] at he
    have hr : Fintype.card H.root = 4 := by omega
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.root by omega)
    have hh := rank_one (rootSystem H) j hr.le
    rw [Subspace.dual_finrank_eq] at hh
    omega
  omega

end
end ZilberPink.Fuchsian.FrickeIdeal
