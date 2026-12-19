import ZilberPink.ACLAnalytic
import ZilberPink.ACUEnds
import ZilberPink.DomainPullback
import ZilberPink.ACBDisk

/-!
# Finite ends for the actual period closure in rank at most one

Restrict to a curve surjecting on the fundamental group and
use its finite disk cover. Limit classes at punctures are
included by taking the closure in the domain quotient.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient PeriodEnds ProjectiveModel.CurveProjection
open Energy.Hermitian PuncturedLine
open scoped Topology

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)

structure PeriodEndCover where
  I : Type
  finite : Finite I
  f : I → ℂ → X
  holomorphic : ∀ i t, t ∈ finiteEnd 0 1 → M.HolomorphicCurveAt (f i) t
  covers : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) =
    closure (⋃ i, (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f i) '' halfDisk)

attribute [instance] PeriodEndCover.finite

theorem exists_periodEndCover (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) ≤ 1) :
    Nonempty (V.PeriodEndCover hs hΓ) := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  obtain ⟨F,hF,hcov⟩ := A.proj.finite_disk_cover
  refine ⟨⟨↥F,inferInstance,fun i => A.f ∘ i.val,
    fun i t ht => A.regular.holomorphicCurveAt (hF i.val i.property t ht),?_⟩⟩
  rw [V.closure_eq_surjectiveCurve hs hΓ hl hp A]
  congr 1
  ext b
  rw [mem_iUnion]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨g,hg,u,hu,rfl⟩ := hcov t
    exact ⟨⟨g,hg⟩,u,hu,rfl⟩
  rintro ⟨g,u,_,rfl⟩
  exact ⟨g.val u,rfl⟩

namespace PeriodEndCover

variable {V hs hΓ} (E : V.PeriodEndCover hs hΓ)

def q (i : E.I) : ℂ → DomainQuotient Γ (V.hodgeDomain z) :=
  V.hodgePeriodMap hΓ hs ∘ M.point ∘ E.f i

theorem family (hl : V.DomainLevel hs z Γ) :
    EndFamily (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))) E.q := by
  refine ⟨?_,?_,E.covers,?_⟩
  · exact fun i t ht => (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp
      (E.holomorphic i t (halfDisk_subset ht)).continuousAt
  · exact fun i b hb => (V.hodgePeriod_extension_of_cluster hs hΓ hl zero_lt_one (E.holomorphic i) hb).1
  intro i t _
  rw [V.hodgePeriodImage_eq hΓ hs]
  exact .of_forall fun s => subset_closure ⟨_,mem_univ _,rfl⟩

theorem analytic_coord (hl : V.DomainLevel hs z Γ) {i : E.I} {t : ℂ} (ht : t ∈ halfDisk)
    {k : ℕ} (L : EmbeddingChart (E.q i t) k) : AnalyticAt ℂ (L.coord ∘ E.q i) t := by
  have hg : M.GermAnalytic (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point) (E.f i t) :=
    V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ L.mem)
  have ha : AnalyticAt ℂ ((L.coord ∘ E.q i) ∘ center t) 0 :=
    (show M.GermAnalytic (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point) (E.f i (center t 0))
      by simpa only [center_zero] using hg).plot (p := E.f i ∘ center t)
      (E.holomorphic i t (halfDisk_subset ht)).plot
  simpa only [Function.comp_def,center_offset] using ha.comp_of_eq (analytic_offset t) (offset_self t)

end PeriodEndCover
end
end ZilberPink.Coordinates.Variation
