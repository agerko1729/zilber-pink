import ZilberPink.FFFrozen

/-!
# Eliminating a constant joint summand by freezing moving fibers

Each extra frozen slot can only shrink the independent Lie
directions of the constant summand. Add a slot whenever it
strictly shrinks that space. At termination, adding the
moving fiber at any point gives the same kernel. Its filtered
rank gives a constant shift. Erasing the frozen slots then
transfers finiteness to the original pair.

The number of extra slots is bounded by the dimension of the
constant point Lie algebra. No arithmetic condition on a
selected point or a constant Hodge structure is used here.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set Module

private theorem exists_min_list {X : Type} (d : List X → ℕ) :
    ∃ L, L.length + d L ≤ d [] ∧ ∀ x, d L ≤ d (x :: L) := by
  suffices ∀ n L, d L = n → ∃ T, T.length + d T ≤ L.length + d L ∧ ∀ x, d T ≤ d (x :: T) by
    simpa only [List.length_nil, zero_add] using this _ [] rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hL
    by_cases ht : ∀ x, d L ≤ d (x :: L)
    · exact ⟨L, le_rfl, ht⟩
    push Not at ht
    obtain ⟨x, hx⟩ := ht
    obtain ⟨T, hl, he⟩ := ih _ (hx.trans_eq hL) (x :: L) rfl
    rw [List.length_cons] at hl
    exact ⟨T, by omega, he⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}
    (V C : WeightedVariation M w)

theorem exists_frozen_axis (z : X) (hC : ∀ x, C.V.H x x = C.V.H z z) :
    ∃ (L : List X) (K : Submodule ℂ (Mat C.r)), L.length + finrank ℂ K ≤ C.V.dimPointLie z ∧
      ∀ x, (V.withFrozen L).axis C x = K := by
  let K := fun L => (V.frozenList L).axis C z
  have hle (L : List X) (x : X) : K (x :: L) ≤ K L :=
    axis_anti C ((V.freeze x).V.directSum_quotient_right (V.frozenList L).V
      ((V.freeze x).weight.trans (V.frozenList L).weight.symm)) z
  obtain ⟨L, hn, hd⟩ := exists_min_list (fun L => finrank ℂ (K L))
  refine ⟨L, K L, hn.trans (Submodule.finrank_mono ((V.frozenList []).axis_le C z)), fun x => ?_⟩
  rw [axis_withFrozen, V.frozenList_axis_eq C _ x z (hC x)]
  exact Submodule.eq_of_le_of_finrank_eq (hle L x) (le_antisymm (Submodule.finrank_mono (hle L x)) (hd x))

theorem withFrozen_quotient (L : List X) :
    ((V.withFrozen L).plus C).V.LocalHodgeQuotient (V.plus C).V :=
  quotient_plus (V.V.directSum_quotient_left (V.frozenList L).V (V.weight.trans (V.frozenList L).weight.symm))
    (Variation.LocalHodgeQuotient.refl _)

variable [IrreducibleSpace X]

/-- After adding finitely many frozen moving slots, forgetting the
constant summand changes all orbit dimensions by the same amount. -/
theorem exists_frozen_shift (z : X) (hC : ∀ x, C.V.H x x = C.V.H z z) :
    ∃ (L : List X) (c : ℤ), L.length ≤ C.V.dimPointLie z ∧ 0 ≤ c ∧
      ∀ Z, ((V.withFrozen L).plus C).V.data.a Z = (V.withFrozen L).V.data.a Z + c := by
  obtain ⟨L, K, hl, hk⟩ := V.exists_frozen_axis C z hC
  let F := parabolicSpace C.V.label (C.V.H z z)
  refine ⟨L, Filtered.rank F K, by omega, Filtered.rank_nonneg _ _, Variation.orbit_shift_of_points ?_⟩
  intro x
  have he := (V.withFrozen L).V.directSum_point_increment C.V ((V.withFrozen L).weight.trans C.weight.symm) x
  change _ = Filtered.rank _ ((V.withFrozen L).axis C x) at he
  rw [hk x, hC x] at he
  exact he

/-- One list, chosen independently of the complex algebraic
input, suffices to eliminate the entire constant summand. -/
theorem exists_frozen_reduction (hs : M.Smooth) (z : X) (hC : ∀ x, C.V.H x x = C.V.H z z) :
    ∃ L : List X, L.length ≤ C.V.dimPointLie z ∧
      ((V.withFrozen L).V.FiniteOptima → (V.plus C).V.FiniteOptima) := by
  obtain ⟨L, c, hl, _, he⟩ := V.exists_frozen_shift C z hC
  exact ⟨L, hl, fun h => (h.shift c he).quotient hs (V.withFrozen_quotient C L)⟩

theorem finiteOptima_plus_of_frozen (hs : M.Smooth) (z : X) (hC : ∀ x, C.V.H x x = C.V.H z z)
    (hf : ∀ L : List X, L.length ≤ C.V.dimPointLie z → (V.withFrozen L).V.FiniteOptima) :
    (V.plus C).V.FiniteOptima := by
  obtain ⟨L, hl, he⟩ := V.exists_frozen_reduction C hs z hC
  exact he (hf L hl)

/-- Testing a single order is sufficient by padding and
subsequently deleting extra slots. -/
theorem finiteOptima_plus_at_order (hs : M.Smooth) (z : X) (hC : ∀ x, C.V.H x x = C.V.H z z)
    {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (hf : ∀ L : List X, L.length = k → (V.withFrozen L).V.FiniteOptima) : (V.plus C).V.FiniteOptima := by
  apply V.finiteOptima_plus_of_frozen C hs z hC
  intro L hL
  let T := L ++ List.replicate (k - L.length) z
  have ht : T.length = k := by
    simp only [T, List.length_append, List.length_replicate]
    omega
  have he : L.Sublist T := List.sublist_append_left _ _
  have hq := quotient_of_sublist ((he.map V.freeze).cons_cons V)
  exact (hf T ht).quotient hs hq

end ZilberPink.Coordinates.WeightedVariation
