import ZilberPink.ACLFull
import ZilberPink.ACLCurve
import ZilberPink.ACKClosure
import ZilberPink.ABPBoundary

/-!
# Analyticity for period dimension at most one

The smooth base may have arbitrary dimension. A
curve surjecting on the fundamental group has the
same period-image closure.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl hΓ

theorem analyticSubset_of_isolated {A : Set (DomainQuotient Γ (V.hodgeDomain z))}
    (hc : IsClosed A) (he : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A → y = x) : AnalyticSubset A := by
  refine ⟨hc,fun C hC _ L => ?_⟩
  let x := project (Γ := Γ) C
  obtain ⟨m,⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl x
  apply (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp
  have ht := B.continuous_recover (B.coord x) (mem_image_of_mem _ B.mem)
  unfold ContinuousWithinAt at ht
  rw [B.left_inv x B.mem] at ht
  have hh := eventually_nhdsWithin_iff.mp (ht.eventually (he x hC))
  apply (ZerosAt.singleton (B.coord x) (B.coord x)).congr
  filter_upwards [hh] with y hy
  apply Iff.symm
  constructor
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    have h := hy (mem_image_of_mem _ hb)
    rw [B.left_inv _ hb] at h
    rw [h ha]
    exact mem_singleton _
  rintro rfl
  exact ⟨x,⟨hC,B.mem⟩,rfl⟩

theorem closure_eq_surjectiveCurve (hp : V.data.p (whole X) ≤ 1) (A : M.SurjectiveCurve) :
    closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) =
      closure (range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ A.f)) :=
  V.closure_eq_of_full_period_map hs hΓ hl A.regular (V.period_surjectiveCurve_full hs A hp).ge
    (V.analytic_curve_closure hs hΓ hl A.proj A.regular)

theorem eventually_regular_period_le_one (hp : V.data.p (whole X) ≤ 1)
    (x : DomainQuotient Γ (V.hodgeDomain z)) :
    let S := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
    ∀ᶠ y in 𝓝 x, y ∈ closure S → y ≠ x → y ∈ S ∧ Regular (closure S) y 1 := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  intro S
  have he : closure S = _ := V.closure_eq_surjectiveCurve hs hΓ hl hp A
  rw [he]
  filter_upwards [V.eventually_regular_curve_closure hs hΓ hl A.proj A.regular x] with y hy h₁ h₂
  obtain ⟨⟨t,rfl⟩,hr⟩ := hy h₁ h₂
  refine ⟨?_,hr⟩
  unfold S
  rw [V.hodgePeriodImage_eq hΓ hs]
  exact ⟨_,mem_univ _,rfl⟩

theorem analyticPeriodClosure_of_period_le_one (hp : V.data.p (whole X) ≤ 1) :
    V.AnalyticPeriodClosure hΓ := by
  constructor
  · obtain ⟨A⟩ := M.exists_surjective_curve hs
    rw [V.closure_eq_surjectiveCurve hs hΓ hl hp A]
    exact V.analytic_curve_closure hs hΓ hl A.proj A.regular
  apply V.analyticSubset_of_isolated hs hΓ hl (V.isClosed_domain_singular hs hΓ hl isClosed_closure)
  intro x _
  filter_upwards [V.eventually_regular_period_le_one hs hΓ hl hp x] with y hy ha
  by_contra he
  exact ha.2 ⟨1,(hy ha.1 he).2⟩

end ZilberPink.Coordinates.Variation
