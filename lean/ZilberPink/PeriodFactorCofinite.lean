import ZilberPink.EqualPeriodCurve
import ZilberPink.PeriodRationalImageOpen

/-!
# Every nonconstant regular pullback misses finitely many periods

Compare with a fundamental-group surjective curve. The projection
to the curve of the equal-period relation has finite or cofinite
image. A finite image would make the pulled-back period constant.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}

private theorem finite_closed (M : ProjectiveModel X n) (hd : sdim (whole X) ≤ 1)
    {U : Set X} (hu : IsClosed U) (hn : U ≠ univ) : U.Finite := by
  letI := M.t1
  letI := M.noetherian
  have hi : Function.Injective (ZilberPink.point : X → Subvariety X) := by
    intro x y he
    exact singleton_injective (congrArg (fun Z : Subvariety X => (Z : Set X)) he)
  exact ((finite_inside_curve (M.height_lt_top _) hd hu hn).preimage hi.injOn).subset
    (fun x hx => singleton_subset_iff.mpr hx)

omit [IrreducibleSpace T] in
theorem ProjectiveModel.RegularInCharts.finite_or_cofinite_image {f : T → X} (hf : N.RegularInCharts M f)
    (hd : sdim (whole X) ≤ 1) {S : Set T} (hS : IsClosed S) :
    (f '' S).Finite ∨ (f '' S)ᶜ.Finite := by
  letI := N.t1
  letI := N.noetherian
  by_cases h : ∃ Y ∈ inside S, hf.imageClosure Y = whole X
  · obtain ⟨Y,hY,he⟩ := h
    obtain ⟨U,ho,hn,hu⟩ := hf.exists_open_in_image Y
    rw [he] at hn hu
    have hl : U ⊆ f '' S := fun x hx => image_mono hY (hu ⟨mem_univ x,hx⟩)
    obtain ⟨x,_,hx⟩ := hn
    exact Or.inr ((finite_closed M hd ho.isClosed_compl (fun h => (h.ge (mem_univ x)) hx)).subset
      (compl_subset_compl.mpr hl))
  left
  have hi (Y : Subvariety T) (hY : Y ∈ maximalMembers (inside S)) : (hf.imageClosure Y : Set X).Finite :=
    finite_closed M hd (hf.imageClosure Y).isClosed (fun he => h ⟨Y,hY.1,SetLike.coe_injective he⟩)
  apply ((finite_maximalMembers_inside hS).biUnion hi).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨Y,hY,hx'⟩ := exists_maximal_inside hS (Z := ZilberPink.point x) (singleton_subset_iff.mpr hx)
  exact mem_iUnion₂.mpr ⟨Y,hY,subset_closure ⟨x,hx' rfl,rfl⟩⟩

namespace Variation

variable (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) ≤ 1)
    {f : T → X} (hf : N.RegularInCharts M f) (hn : (V.pullback hf).data.p (whole T) ≠ 0)

include hs hl hp hf hn

theorem infinite_chosen_pullback_one : (range (V.chosenPeriodMap hΓ ∘ f)).Infinite := by
  intro h
  let J := range (V.chosenPeriodMap hΓ ∘ f)
  letI : Finite J := h.to_subtype
  let E := fun b : J => V.chosenPeriodMap hΓ ⁻¹' {b.val}
  have hE (b : J) : IsClosed (E b) := V.isClosed_domain_fiber_one hs hΓ hl hp b.val
  have hcov : ∀ x ∈ (whole T : Set T), ∃ b : J, x ∈ f ⁻¹' E b :=
    fun t _ => ⟨⟨_,mem_range_self t⟩,rfl⟩
  obtain ⟨b,hb⟩ := Cover.one_member (whole T).isIrreducible _ (fun b => (hE b).preimage hf.continuous) hcov
  have hh : (hf.imageClosure (whole T) : Set X) ⊆ E b := closure_minimal (image_subset_iff.mpr hb) (hE b)
  apply hn
  rw [V.pullback_period hf hs]
  exact V.period_eq_zero_of_chosenPeriodMap_constant hΓ (fun _ hx _ hy =>
    (show V.chosenPeriodMap hΓ _ = b.val from hh hx).trans (hh hy).symm)

theorem finite_missing_of_nonconstant_one :
    (range (V.chosenPeriodMap hΓ) \ range (V.chosenPeriodMap hΓ ∘ f)).Finite := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  let P := V.chosenPeriodMap hΓ
  let S := {u : N.Product A.C.M | P (f u.fst) = P (A.f u.snd)}
  have hc : IsClosed S := V.isClosed_equal_period_one hs hΓ hl (hf.comp (N.regular_fst A.C.M))
    (A.regular.comp (N.regular_snd A.C.M)) hp
  let R := Product.snd '' S
  have he (x : A.C.X) : x ∈ R ↔ P (A.f x) ∈ range (P ∘ f) := by
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.fst,hu⟩
    rintro ⟨y,hy⟩
    exact ⟨⟨y,x⟩,hy,rfl⟩
  have hd : sdim (whole A.C.X) ≤ 1 := by simp only [sdim,← A.proj.smooth.eq_height,Nat.cast_one,le_refl]
  have hh := V.finite_missing_chosen hs hΓ hl hp A
  rcases (N.regular_snd A.C.M).finite_or_cofinite_image hd hc with h | h
  · exfalso
    apply V.infinite_chosen_pullback_one hs hΓ hl hp hf hn
    refine (hh.union (h.image (P ∘ A.f))).subset ?_
    rintro _ ⟨x,rfl⟩
    by_cases hj : P (f x) ∈ range (P ∘ A.f)
    · obtain ⟨y,hy⟩ := hj
      exact Or.inr ⟨y,(he y).mpr ⟨x,hy.symm⟩,hy⟩
    exact Or.inl ⟨mem_range_self _,hj⟩
  refine (hh.union (h.image (P ∘ A.f))).subset ?_
  rintro b ⟨hb,hb'⟩
  by_cases hj : b ∈ range (P ∘ A.f)
  · obtain ⟨y,rfl⟩ := hj
    exact Or.inr ⟨y,fun h => hb' ((he y).mp h),rfl⟩
  exact Or.inl ⟨hb,hj⟩

end Variation
end ZilberPink.Coordinates
