import ZilberPink.MTListPullback
import ZilberPink.MTRegularQuotient

/-!
# Projection ranks for ordered lists

A projection may keep any sublist of the summands. When the
summands themselves come from coordinate maps, it suffices
to check that the retained coordinate maps commute with the
projection on the base.
-/

namespace ZilberPink.Coordinates.WeightedVariation

variable {X T B : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace B]
    {n m d : ℕ} {w : ℤ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {P : ProjectiveModel B d} {f : X → T} (hf : M.RegularInCharts N f)

/-- The composed map declares exactly the same fiber markings. -/
theorem pullback_eq_of_comp {g : T → B} {g' : X → B}
    (hg : N.RegularInCharts P g) (hg' : M.RegularInCharts P g') (U : WeightedVariation P w)
    (he : g ∘ f = g') :
    pullback hf (pullback hg U) = pullback hg' U := by
  subst g'
  rfl

/-- A commuting list of coordinate maps gives the required sublist
of variations, even if a coordinate occurs more than once. -/
theorem pullback_sublist_of_projections {I J : Type} {u : I → X → B} {v : J → T → B}
    (hu : ∀ i, M.RegularInCharts P (u i)) (hv : ∀ j, N.RegularInCharts P (v j))
    (U : WeightedVariation P w) {L : List I} {K : List J} {e : J → I}
    (h : (K.map e).Sublist L) (he : ∀ j ∈ K, v j ∘ f = u (e j)) :
    ((K.map (fun j => pullback (hv j) U)).map (pullback hf)).Sublist
      (L.map (fun i => pullback (hu i) U)) := by
  have hh : (K.map (fun j => pullback (hv j) U)).map (pullback hf) =
      (K.map e).map (fun i => pullback (hu i) U) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun j hj => pullback_eq_of_comp hf (hv j) (hu (e j)) U (he j hj)
  rw [hh]
  exact h.map _

variable [IrreducibleSpace X] [IrreducibleSpace T] (hs : M.Smooth) (ht : N.Smooth)
    {L : List (WeightedVariation M w)} {K : List (WeightedVariation N w)}
    (h : (K.map (pullback hf)).Sublist L) {Z Y : Subvariety X}

include h hs ht in
theorem projectionRanks_of_pullback_sublist (hle : Z ≤ Y) :
    Filtered.ProjectionRanks ((sum L).V.data.a Z) ((sum L).V.data.a Y)
      ((sum K).V.data.a (hf.imageClosure Z)) ((sum K).V.data.a (hf.imageClosure Y)) :=
  (quotient_of_pullback_sublist hf h).projectionRanks_imageClosure hs ht hle

include h hs ht in
theorem increment_of_pullback_sublist (hle : Z ≤ Y) :
    (sum L).V.data.a Z - (sum K).V.data.a (hf.imageClosure Z) ≤
      (sum L).V.data.a Y - (sum K).V.data.a (hf.imageClosure Y) :=
  (projectionRanks_of_pullback_sublist hf hs ht h hle).increment

include h hs ht in
theorem max_of_pullback_sublist {x : X} (hx : x ∈ (Y : Set X))
    (hm : (sum L).V.pointOrbitRank x = (sum L).V.data.a Y) :
    (sum K).V.pointOrbitRank (f x) = (sum K).V.data.a (hf.imageClosure Y) :=
  (quotient_of_pullback_sublist hf h).max_of_max_imageClosure hs ht hx hm

end ZilberPink.Coordinates.WeightedVariation
