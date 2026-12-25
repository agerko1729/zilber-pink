import ZilberPink.Geometric.Factors
import ZilberPink.ModelConjugation.Dimensions
import ZilberPink.ModelConjugation.Directions

/-!
# Stationary dimension on a dominant correspondence
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight)

/-- The two projections can have arbitrary fibers. -/
theorem productSum_moving_of_dominant {Y : Subvariety (A.product B).X}
    (ha : V.restrictedMonodromyRank (whole A.X) = V.data.a (whole A.X))
    (hb : W.restrictedMonodromyRank (whole B.X) = W.data.a (whole B.X))
    (hf : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (hg : (A.M.regular_snd B.M).imageClosure Y = whole B.X) :
    (V.productSum W hw).restrictedMonodromyRank (A := A.product B) Y =
      (V.productSum W hw).data.a Y := by
  let C := A.product B
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  let U : WeightedVariation C.M V.weight := ⟨r,V.pullback f,rfl⟩
  let T : WeightedVariation C.M V.weight := ⟨s,W.pullback g,hw⟩
  have hu : U.V.restrictedMonodromyRank Y = U.V.data.a Y := by
    refine (V.pullback_restrictedMonodromyRank (B := C) f Y).trans
      (Eq.trans ?_ (V.pullback_ranks f A.smooth Y).2.symm)
    exact (congrArg V.restrictedMonodromyRank hf).trans (ha.trans (congrArg V.data.a hf.symm))
  have ht : T.V.restrictedMonodromyRank Y = T.V.data.a Y := by
    refine (W.pullback_restrictedMonodromyRank (B := C) g Y).trans
      (Eq.trans ?_ (W.pullback_ranks g B.smooth Y).2.symm)
    exact (congrArg W.restrictedMonodromyRank hg).trans (hb.trans (congrArg W.data.a hg.symm))
  have h := (plus_monodromy_bounds T U Y).2
  rw [hu,ht,sub_self,sub_self,add_zero] at h
  exact le_antisymm ((T.plus U).V.restrictedMonodromyRank_bounds Y).2 (sub_nonpos.mp h)

end
end ZilberPink.Coordinates.Variation

/-!
## Conjugating a dominant correspondence

On the square of a variation with no generic stationary orbit
dimension, a correspondence dominant on both sides has no
stationary orbit dimension. This applies also to its image under
a field automorphism. Comparison of moving dimensions suffices.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

private theorem dominant {C : ModelObj} {f : C.X → B.X} (hf : C.M.RegularInCharts B.M f)
    {σ : ℂ ≃+* ℂ} (A : Action B σ) (D : Action C σ) (h : ∀ x, f (D.e x) = A.e (f x))
    {Y : Subvariety C.X} (hy : hf.imageClosure Y = whole B.X) :
    hf.imageClosure (D.var Y) = whole B.X := by
  have he : hf.imageClosure (D.var Y) = A.var (hf.imageClosure Y) :=
    hf.imageClosure_action D.e A.e (fun x => (h x).symm) Y
  rw [he,hy]
  exact SetLike.coe_injective (show A.e '' univ = univ by rw [image_univ,A.e.surjective.range_eq])

theorem parameters_square (hm : V.restrictedMonodromyRank (whole B.X) = V.data.a (whole B.X)) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ),
      ∃ D : Action (B.product B) σ,
        (∀ x y, D.e (Secants.pair B x y) = Secants.pair B (A.e x) (A.e y)) ∧
        ∀ Y, (B.M.regular_fst B.M).imageClosure Y = whole B.X →
          (B.M.regular_snd B.M).imageClosure Y = whole B.X →
          (B.M.regular_fst B.M).imageClosure (D.var Y) = whole B.X ∧
          (B.M.regular_snd B.M).imageClosure (D.var Y) = whole B.X ∧
          (V.productSum V rfl).data.a (D.var Y) = (V.productSum V rfl).data.a Y := by
  let C := B.product B
  let W : Variation C.M (r+r) := V.productSum V rfl
  obtain ⟨S,hS⟩ := conjugate_dimensions W
  obtain ⟨T,hT⟩ := parameters_all fun b => parameters_map C B (Secants.regular_side B b)
  refine ⟨S ∪ T,fun σ hσ A => ?_⟩
  obtain ⟨⟨D⟩,hD⟩ := hS σ (hσ.mono Finset.subset_union_left)
  have ht (b) := hT σ (hσ.mono Finset.subset_union_right) b D A
  refine ⟨D,fun _ _ => ProjectiveModel.Product.ext (ht true _) (ht false _),fun Y hf hg => ?_⟩
  have hf' := dominant (B := B) (C := C) (B.M.regular_fst B.M) A D (ht true) hf
  have hg' := dominant (B := B) (C := C) (B.M.regular_snd B.M) A D (ht false) hg
  exact ⟨hf',hg',(V.productSum_moving_of_dominant V rfl hm hm hf' hg').symm.trans
    ((hD D Y).1.trans (V.productSum_moving_of_dominant V rfl hm hm hf hg))⟩

end
end ZilberPink.Coordinates.ModelConjugation
