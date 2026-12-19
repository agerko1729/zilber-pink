import ZilberPink.PeriodExcessChart
import ZilberPink.SubperiodRelation
import ZilberPink.PeriodCornerBranch
import ZilberPink.DomainCurves
import ZilberPink.PeriodFactorPullback

/-!
# Adding affine coordinates of the generic fiber dimension separates nearby periods
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl hΓ

open Module PeriodSymmetry

theorem exists_separating_open (hQ : Γ ≤ isometries (V.Q z)) (hI : ∀ e ∈ Γ, e.integral) :
    ∃ (l : ℕ) (j : Fin n) (q : Fin l → Fin n) (U : Set X), (l:ℤ) = sdim (whole X) - V.data.p (whole X) ∧
      IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, M.rep y j ≠ 0 ∧
        M.Near y (fun u => u ∈ V.flagFiber y y → M.chart j u ∘ q = M.chart j y ∘ q → u = y) := by
  let P := V.chartPeriod hs hΓ
  let R := {t : M.Product M | V.chosenPeriodMap hΓ t.fst = V.chosenPeriodMap hΓ t.snd}
  have hR : IsClosed R := V.isClosed_period_relation hs hΓ hl
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (P z)
  let F := L.coord ∘ P
  have hi (x : X) : M.Near x (fun y => P y = P x ↔ y ∈ V.flagFiber x x) :=
    (V.near_polarizedPeriod_eq_iff hΓ hQ hI hs (V.covers x)).mono fun _ h => Subtype.ext_iff.trans h
  have ho (x : X) (hx : P x ∈ L.region) : M.Near x (fun y => P y ∈ L.region) :=
    (M.eventually_point_iff x (fun t => V.hodgePeriodMap hΓ hs t ∈ L.region)).mp
      (((V.continuous_hodgePeriodMap hΓ hs).tendsto _).eventually (L.isOpen.mem_nhds hx))
  have hn : M.Near z (fun x => M.GermAnalytic F x ∧ M.Near x (fun y => F y = F x ↔ y ∈ V.flagFiber x x)) := by
    refine (ho _ L.mem).mono fun x hx => ⟨V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ hx),?_⟩
    refine ((ho x hx).and (hi x)).mono fun y hy => ?_
    exact Iff.trans ⟨L.injective hy.1 hx,congrArg L.coord⟩ hy.2
  obtain ⟨A⟩ := hs.2.immersedPlot z
  obtain ⟨hb,hr⟩ := V.rank_separating_period_coordinates hs A.toLocalPlot hn
  have hp : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  have hle := V.period_le_sdim (whole X)
  let l := (sdim (whole X) - V.data.p (whole X)).toNat
  have hl' : (l:ℤ) = sdim (whole X) - V.data.p (whole X) := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  obtain ⟨q,U,hU,hu,hq⟩ := A.open_joint (l := l) hR hn.self.1
    (fun u v h => congrArg L.coord ((V.hodgePeriodMap_eq_iff hs hΓ u v).mpr h))
    ((hr.and_eventually hb).mono (fun _ h => by unfold sdim at hl';omega))
  refine ⟨l,A.j,q,U,hl',hU,hu,fun y hy => ⟨(hq y hy).1,?_⟩⟩
  exact ((hi y).and (hq y hy).2).mono fun u h hf => h.2 ((V.hodgePeriodMap_eq_iff hs hΓ u y).mp (h.1.mpr hf))
end
end ZilberPink.Coordinates.Variation
