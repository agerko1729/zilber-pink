import ZilberPink.PeriodFactorCofinite
import ZilberPink.PeriodFactorPullback
import ZilberPink.ADFCriterion

/-!
# Finiteness detected by any nonconstant pullback

In period dimension one a nonconstant regular pullback
has the same generic orbit dimension. Its image misses
only finitely many periods. Neither dominance nor an
assumption on the map of fundamental groups is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M r)
    (hs : M.Smooth) (hp : V.data.p (whole X) = 1) {f : T → X} (hf : N.RegularInCharts M f)
    (hn : (V.pullback hf).data.p (whole T) ≠ 0)

theorem finiteOptima_iff_actual_exceptional_one (hs : M.Smooth) (hp : V.data.p (whole X) = 1) (z : X) :
    V.FiniteOptima ↔ (V.chosenPeriodMap (z := z) le_rfl '' V.exceptionalPoints).Finite :=
  (V.finite_union_iff_finiteOptima_one hs le_rfl (V.monodromy_domainLevel hs z) hp).symm.trans
    (V.finite_union_iff_exceptional_periods_one hs le_rfl (V.monodromy_domainLevel hs z) hp)

include hs hp hn

theorem period_nonconstant_one : (V.pullback hf).data.p (whole T) = 1 := by
  have hh := V.period_mono (le_whole (hf.imageClosure (whole T)))
  have hu := V.pullback_period hf hs (whole T)
  have hl : 0 ≤ (V.pullback hf).data.p (whole T) := Int.natCast_nonneg _
  omega

theorem exceptionalPoints_nonconstant_one : (V.pullback hf).exceptionalPoints = f ⁻¹' V.exceptionalPoints := by
  have h : V.data.p (hf.imageClosure (whole T)) = V.data.p (whole X) := by
    rw [← V.pullback_period hf hs, V.period_nonconstant_one hs hp hf hn, hp]
  have hd := V.domain_eq_smooth hs (le_whole _) (V.group_eq_of_full_period hs h)
  ext x
  change (V.pullback hf).pointOrbitRank x + 2 ≤ (V.pullback hf).data.a (whole T) ↔ _
  rw [V.pullback_pointOrbitRank,(V.pullback_ranks hf hs _).2,hd]
  rfl

private theorem finiteOptima_of_pullback_values (z : X)
    (h : ((V.chosenPeriodMap (z := z) le_rfl ∘ f) '' (V.pullback hf).exceptionalPoints).Finite) : V.FiniteOptima := by
  let F := V.chosenPeriodMap (z := z) le_rfl
  have hm := V.finite_missing_of_nonconstant_one hs le_rfl (V.monodromy_domainLevel hs z) hp.le hf hn
  apply (V.finiteOptima_iff_actual_exceptional_one hs hp z).mpr
  refine (hm.union h).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  by_cases hh : F x ∈ range (F ∘ f)
  · obtain ⟨y,hy⟩ := hh
    refine Or.inr ⟨y,?_,hy⟩
    rw [V.exceptionalPoints_nonconstant_one hs hp hf hn]
    change V.pointOrbitRank (f y) + 2 ≤ _
    rw [V.pointOrbitRank_eq_of_chosen le_rfl hy]
    exact hx
  exact Or.inl ⟨mem_range_self _,hh⟩

theorem finiteOptima_iff_nonconstant_one (ht : N.Smooth) :
    V.FiniteOptima ↔ (V.pullback hf).FiniteOptima := by
  refine ⟨fun h => h.regular_pullback hf hs,fun h => ?_⟩
  let t := Classical.arbitrary T
  let W := V.pullback hf
  let F := V.chosenPeriodMap (z := f t) le_rfl ∘ f
  let G := W.chosenPeriodMap (z := t) le_rfl
  have hk (b) : (F '' (G ⁻¹' {b})).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨γ,hγ⟩ := (W.actual_period_eq_iff_path t).mp ((show G x = b from hx).trans hy.symm)
    apply (V.actual_period_eq_iff_path (f t)).mpr
    exact ⟨hf.onPath γ, (V.pullback_transportChange hf γ) ▸ hγ⟩
  have hv := (W.finiteOptima_iff_actual_exceptional_one ht (V.period_nonconstant_one hs hp hf hn) t).mp h
  apply V.finiteOptima_of_pullback_values hs hp hf hn (f t)
  refine (hv.biUnion (fun b _ => hk b)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hx,x,rfl,rfl⟩

theorem finiteOptima_iff_nonconstant_curve (ht : N.Smooth) (hd : sdim (whole T) ≤ 1) :
    V.FiniteOptima ↔ (optima (V.pullback hf).data.e univ).Finite := by
  constructor
  · intro h
    have he : inside (univ : Set T) = univ := eq_univ_of_forall (fun _ => subset_univ _)
    rw [← he]
    exact h.regular_pullback hf hs _ isClosed_univ
  intro h
  let z := Classical.arbitrary X
  exact V.finiteOptima_of_pullback_values hs hp hf hn z
    (((V.pullback hf).exceptionalPoints_iff_optima_curve ht hd).mpr h |>.image _)

theorem finite_union_iff_nonconstant_curve {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (ht : N.Smooth) (hd : sdim (whole T) ≤ 1) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔ (optima (V.pullback hf).data.e univ).Finite :=
  (V.finite_union_iff_finiteOptima_one hs hΓ hl hp).trans (V.finiteOptima_iff_nonconstant_curve hs hp hf hn ht hd)

end ZilberPink.Coordinates.Variation
