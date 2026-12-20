import ZilberPink.SlopeMonodromyExact

/-!
# The largest dimension drop under adjoining frozen fibers
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

private theorem swap (U V : WeightedVariation B.M w) : (U.plus V).V.LocalHodgeRepresentation (V.plus U).V :=
  representation_pair (U.V.directSum_quotient_right V.V (U.weight.trans V.weight.symm)).representation
    (U.V.directSum_quotient_left V.V (U.weight.trans V.weight.symm)).representation

theorem slope_adjoin (L : List B.X) {S : Set B.X} (hs : S.Nonempty) : slope (adjoin W L) S = slope W S :=
  (le_antisymm (slope_le_of_representation (swap W (samples W L)) hs)
    (slope_le_of_representation (swap (samples W L) W) hs)).trans
      (slope_plus_fixed W (samples W L) (samples_period W L _) hs)

theorem adjoin_period (L : List B.X) : (adjoin W L).V.data.p = W.V.data.p := by
  apply (Variation.period_eq_iff_same_contractions B.smooth).mpr
  intro Y
  rw [← slope_zero_iff,← slope_zero_iff,slope_adjoin W L Y.isIrreducible.1]

variable {Y : Subvariety B.X} {S : Set B.X} (hS : S ⊆ (Y : Set B.X)) (hs : S.Nonempty)

include hS hs in
theorem width_drop (L : List B.X) : width W Y L - width W S L ≤ slope W Y - slope W S := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨x,hx,hg⟩ := width_attained W S ⟨y,hy⟩ (y :: L)
  have hr : (adjoin W (y :: L)).V.LocalHodgeRepresentation (adjoin W L).V :=
    representation_plus (add_sample W L y).representation (Variation.LocalHodgeRepresentation.refl W.V)
  have h := hr.increment B.smooth (show point x ≤ Y from singleton_subset_iff.mpr (hS hx))
  rw [Variation.domain_point,Variation.domain_point] at h
  have hm := width_eq_of_mem W (hS hy) (show y ∈ y :: L from List.mem_cons_self)
  have hu := slope_le_width W S ⟨y,hy⟩ (y :: L)
  have hv := gain_le_width W S L hx
  rw [gain_eq] at hg hv
  rw [width_domain] at hm ⊢
  omega

include hS hs in
theorem width_drop_attained : ∃ L : List B.X, (∀ x ∈ L, x ∈ S) ∧
    width W Y L - width W S L = slope W Y - slope W S := by
  obtain ⟨L,hL,he⟩ := attained_inside W S hs
  have h := width_drop W hS hs L
  have hu := slope_le_width W Y Y.isIrreducible.1 L
  exact ⟨L,hL,by omega⟩

theorem bound_iff (Y : Subvariety B.X) (arith : Prop) (k : ℤ) :
    Bound W Y arith k ↔ ∀ L, ¬ PointExcess.Dense arith (adjoin W L).V Y (k+1) := by
  refine ⟨fun h L hd => ?_,bound_of_adjoin W Y⟩
  let T := PointExcess.drops arith (adjoin W L).V Y (k+1)
  have hs : T ⊆ (Y : Set B.X) := fun _ hx => hx.1
  have hu := (width_drop W hs hd.nonempty L).trans (h T hs hd (fun a _ hx => hx.2.1 a))
  obtain ⟨x,hx,he⟩ := width_attained W T hd.nonempty L
  have ht := hx.2.2
  rw [Variation.source_defect_sdim] at ht
  rw [width_domain,← he,gain_eq] at hu
  omega

end
end ZilberPink.Coordinates.JointGrowth
