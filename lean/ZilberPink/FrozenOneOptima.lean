import ZilberPink.FrozenOneComparison

/-!
# Replacing a period-zero summand by finitely many single samples

The choice of samples is independent of the collection of
eligible competitors. Each test adjoins just one fiber.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)

theorem exists_finite_samples (hp : C.V.data.p (whole B.X) = 0) (S : Set B.X) :
    ∃ F ⊆ S, F.Finite ∧ ∀ (A : Set (Subvariety B.X)), ∀ Y ∈ optima (W.plus C).V.data.e A,
      ((Y : Set B.X) ∩ S).Nonempty → ∃ x ∈ F, Y ∈ optima (W.V.frozenPair x).data.e A := by
  let z := Classical.arbitrary B.X
  let I := kernel C W z '' S
  letI : Finite I := ((kernel_finite C W z).subset (image_subset_range _ _)).to_subtype
  choose x hx he using fun i : I => i.property
  refine ⟨range x,range_subset_iff.mpr hx,finite_range _,?_⟩
  rintro A Y hY ⟨y,hy,hy'⟩
  let i : I := ⟨_,mem_image_of_mem _ hy'⟩
  exact ⟨x i,mem_range_self _,optimal C W z hp (he i).le hy hY⟩

theorem optima_cover (hp : C.V.data.p (whole B.X) = 0) :
    ∃ F : Set B.X, F.Finite ∧ ∀ A : Set (Subvariety B.X),
      optima (W.plus C).V.data.e A ⊆ ⋃ x ∈ F, optima (W.V.frozenPair x).data.e A := by
  obtain ⟨F,_,hf,h⟩ := exists_finite_samples W C hp univ
  refine ⟨F,hf,fun A Y hY => mem_iUnion₂.mpr ?_⟩
  obtain ⟨x,hx,hy⟩ := h A Y hY (by rw [inter_univ];exact Y.isIrreducible.1)
  exact ⟨x,hx,hy⟩

theorem finiteOptima (hp : C.V.data.p (whole B.X) = 0) (h : ∀ x, (W.V.frozenPair x).FiniteOptima) :
    (W.plus C).V.FiniteOptima := by
  obtain ⟨F,hF,hc⟩ := optima_cover W C hp
  exact fun A ha => (hF.biUnion (fun x _ => h x A ha)).subset (hc _)

theorem moving_finiteOptima {z : B.X} (D : W.V.MonodromySplit B.smooth z)
    (h : ∀ x, (D.moving.variation.frozenPair x).FiniteOptima) : W.V.FiniteOptima := by
  have he : D.joint.V.FiniteOptima := finiteOptima D.moving.weighted D.fixed.weighted D.zero h
  exact he.shift 0 (fun Y => by rw [D.orbit,add_zero])

end
end ZilberPink.Coordinates.FrozenOne
