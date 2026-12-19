import ZilberPink.SPModelObj
import ZilberPink.ImagePeriodCoordinates
import ZilberPink.ACSPreimage
import ZilberPink.DomainCurves

/-!
# Algebraic dimensions from equality of the period and coordinate fibers
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) {A : ModelObj} {q : A.X → X} {f : A.X → T}
    (hq : A.M.RegularInCharts M q) (hf : A.M.RegularInCharts N f)

include hs hl in
theorem period_dimension_of_classes (Y : Subvariety A.X)
    (h : ∀ a ∈ (Y : Set A.X), ∀ b ∈ (Y : Set A.X),
      f a = f b ↔ V.chosenPeriodMap hΓ (q a) = V.chosenPeriodMap hΓ (q b)) :
    V.data.p (hq.imageClosure Y) = sdim (hf.imageClosure Y) := by
  obtain ⟨U,F,ho,ha,hm,he⟩ := hf.exists_image_coordinates Y
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  have heq (u t : M.Points) : V.hodgePeriodMap hΓ hs t = V.hodgePeriodMap hΓ hs u ↔
      W.hodgePeriodMap hΓ' hs t = W.hodgePeriodMap hΓ' hs u := by
    rw [← R.periodMap_eq hΓ,← R.periodMap_eq hΓ]
    exact R.identification.homeo.injective.eq_iff.symm
  let D := W.pullback hq
  have hn (u) (hu : u ∈ (Y : Set A.X) ∩ U) :
      A.M.Near u (fun t => t ∈ (Y : Set A.X) → (F t = F u ↔ t ∈ D.flagFiber u u)) := by
    have hp {P : X → Prop} (hh : M.Near (q u) P) : A.M.Near u (fun t => P (q t)) :=
      (A.M.eventually_point_iff u (fun v => P (q (A.M.value v)))).mp
        ((hq.onPoints.continuous.tendsto (A.M.point u)).eventually
          ((M.eventually_point_iff (q u) (fun v => P (M.value v))).mpr hh))
    refine (((A.M.isOpen_points_iff _).mp ho u hu.2).and
      (hp (W.near_polarizedPeriod_eq_iff hΓ' R.isometry R.integral hs (W.covers (q u))))).mono fun t ht hY => ?_
    exact (he t ⟨hY,ht.1⟩ u hu).trans ((h t hY u hu.1).trans
      ((V.hodgePeriodMap_eq_iff hs hΓ (q t) (q u)).symm.trans ((heq _ _).trans (Subtype.ext_iff.trans ht.2))))
  have hh : ((Y : Set A.X) ∩ U).Nonempty := by
    by_contra! he'
    rw [he',image_empty] at hm
    exact hm IsMeagre.empty
  have h₁ := D.period_le_of_local_fibers A.smooth ho ha hh (fun u hu =>
    (hn u hu).mono fun _ ht hY => (ht hY).mp)
  have h₂ := D.le_period_of_nonmeagre_image A.smooth ho ha hm (fun u hu =>
    (hn u hu).mono fun _ ht hY => (ht hY).mpr)
  rw [show D.data.p Y = _ from W.pullback_period hq hs Y,R.lattice.data_eq hs] at h₁ h₂
  exact le_antisymm h₁ h₂
end
end ZilberPink.Coordinates.Variation
