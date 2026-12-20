import ZilberPink.FFMinimum

/-!
# Freezing samples from a specified subset

The independent Lie directions of the fixed summand after
freezing the list attain a common upper bound at every point
of the specified subset. This is enough even when the generic
group on that subset is smaller than the ambient one.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set Module
noncomputable section
private theorem exists_min_on {X : Type} (d : List X → ℕ) (T : Set X) :
    ∃ L, (∀ x ∈ L, x ∈ T) ∧ L.length + d L ≤ d [] ∧ ∀ x ∈ T, d L ≤ d (x :: L) := by
  suffices ∀ n L, d L = n → (∀ x ∈ L, x ∈ T) → ∃ U, (∀ x ∈ U, x ∈ T) ∧
      U.length + d U ≤ L.length + d L ∧ ∀ x ∈ T, d U ≤ d (x :: U) by
    simpa only [List.length_nil,zero_add] using this _ [] rfl (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hd hL
    by_cases ht : ∀ x ∈ T, d L ≤ d (x :: L)
    · exact ⟨L,hL,le_rfl,ht⟩
    push Not at ht
    obtain ⟨x,hx,he⟩ := ht
    obtain ⟨U,hU,hl,hu⟩ := ih _ (he.trans_eq hd) (x :: L) rfl (by simpa only [List.forall_mem_cons] using And.intro hx hL)
    rw [List.length_cons] at hl
    exact ⟨U,hU,by omega,hu⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}
    (V C : WeightedVariation M w) (z : X) (T : Set X)

theorem exists_axis_on (hC : ∀ x, C.V.H x x = C.V.H z z) :
    ∃ (L : List X) (K : Submodule ℂ (Mat C.r)), (∀ x ∈ L, x ∈ T) ∧ L.length + finrank ℂ K ≤ C.V.dimPointLie z ∧
      (∀ x, (V.withFrozen L).axis C x ≤ K) ∧ ∀ x ∈ T, (V.withFrozen L).axis C x = K := by
  let K := fun L => (V.frozenList L).axis C z
  have hle (L : List X) (x : X) : K (x :: L) ≤ K L :=
    axis_anti C ((V.freeze x).V.directSum_quotient_right (V.frozenList L).V
      ((V.freeze x).weight.trans (V.frozenList L).weight.symm)) z
  obtain ⟨L,hL,hn,hd⟩ := exists_min_on (fun L => finrank ℂ (K L)) T
  have he (x : X) : (V.withFrozen L).axis C x = K (x :: L) :=
    (V.axis_withFrozen C L x).trans (V.frozenList_axis_eq C _ x z (hC x))
  refine ⟨L,K L,hL,hn.trans (Submodule.finrank_mono ((V.frozenList []).axis_le C z)),
    fun x => (he x).le.trans (hle L x),fun x hx => (he x).trans ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq (hle L x) (le_antisymm (Submodule.finrank_mono (hle L x)) (hd x hx))

theorem exists_shift_on (hC : ∀ x, C.V.H x x = C.V.H z z) :
    ∃ (L : List X) (c : ℤ), (∀ x ∈ L, x ∈ T) ∧ L.length ≤ C.V.dimPointLie z ∧ 0 ≤ c ∧
      (∀ x, ((V.withFrozen L).plus C).V.pointOrbitRank x - (V.withFrozen L).V.pointOrbitRank x ≤ c) ∧
      (∀ x ∈ T, ((V.withFrozen L).plus C).V.pointOrbitRank x - (V.withFrozen L).V.pointOrbitRank x = c) := by
  obtain ⟨L,K,hL,hl,hle,hk⟩ := V.exists_axis_on C z T hC
  let F := parabolicSpace C.V.label (C.V.H z z)
  have he (x : X) : ((V.withFrozen L).plus C).V.pointOrbitRank x - (V.withFrozen L).V.pointOrbitRank x =
      Filtered.rank F ((V.withFrozen L).axis C x) := by
    have hu := (V.withFrozen L).V.directSum_point_increment C.V ((V.withFrozen L).weight.trans C.weight.symm) x
    change _ = Filtered.rank _ ((V.withFrozen L).axis C x) at hu
    rw [hC x] at hu
    exact hu
  exact ⟨L,Filtered.rank F K,hL,by omega,Filtered.rank_nonneg _ _,
    fun x => (he x).trans_le (Filtered.rank_mono F (hle x)),fun x hx => by rw [he,hk x hx]⟩

end
end ZilberPink.Coordinates.WeightedVariation
