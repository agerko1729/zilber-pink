import ZilberPink.ChosenPolarization
import ZilberPink.Curve
import ZilberPink.IntegralFlags
import ZilberPink.SaturatedPeriod

/-!
# The marked image when the period dimension vanishes

Full period rank is realized by every point. Classical connectedness
gives constancy modulo monodromy, hence modulo any allowed larger
group. Under integral isometries the orbit of this one filtration
contains no distinct filtrations near any of its polarized frames.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}

attribute [local instance] ProjectiveModel.pathConnected_points

theorem periodMap_eq_of_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0) (z x y : X) :
    V.periodMap z x = V.periodMap z y := by
  letI := M.t1
  have hnear (u : X) : M.Near u (fun v => V.periodMap z v = V.periodMap z u) := by
    have hle : V.data.p (whole X) ≤ V.data.p (point u) := hp.le.trans (Int.natCast_nonneg _)
    obtain ⟨w, hw, hh⟩ := V.near_periodMap_of_full_rank hs hle z
    have he : w = u := hw
    subst w
    refine hh.mono fun v hv => ?_
    obtain ⟨t, ht, ht', _⟩ := hv
    exact ht'.symm.trans (congrArg (V.periodMap z) ht)
  have hl : IsLocallyConstant (V.periodMap z ∘ M.value) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    exact (M.eventually_point_iff (M.value u) _).mpr (hnear (M.value u))
  exact hl.apply_eq_of_preconnectedSpace (M.point x) (M.point y)

variable (hΓ : V.monodromyGroup z ≤ Γ)

theorem chosenPeriodMap_eq_of_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0) (x y : X) :
    V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y :=
  congrArg (V.toFlagQuotient hΓ) (V.periodMap_eq_of_period_zero hs hp z x y)

private theorem exists_flag_transport_of_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
    {C B : Mat r} (hC : C ∈ V.chosenImage hΓ (whole X)) (hB : B ∈ V.chosenImage hΓ (whole X)) :
    ∃ e ∈ Γ, ∀ p, step V.label B p = e.l.mulVec '' step V.label C p := by
  obtain ⟨C', ⟨x, _, hx⟩, rfl⟩ := hC
  obtain ⟨B', ⟨y, _, hy⟩, rfl⟩ := hB
  exact (flagClass_eq_iff _ _ C' B').mp (hx.symm.trans ((V.chosenPeriodMap_eq_of_period_zero hΓ hs hp x y).trans hy))

/-- Local constancy of the filtration on the inverse image in
frames. The frame at the center need only represent a flag in
the chosen period image. -/
theorem eventually_step_eq_of_period_zero_chosen (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) {C : Mat r} (h : C ∈ V.chosenImage hΓ (whole X)) :
    ∀ᶠ B in 𝓝 C, B ∈ V.chosenImage hΓ (whole X) → ∀ p, step V.label B p = step V.label C p := by
  have hpol := V.chosenImage_polarized hΓ hQ (whole X)
  have hC := hpol h
  have ht : Tendsto (fun B : Mat r => (C, B)) (𝓝 C) (𝓝 (C, C)) := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually (eventually_integralFlagTransports_subset hC hC)] with B hnear hB
  obtain ⟨e, he, hflag⟩ := V.exists_flag_transport_of_period_zero hΓ hs hp h hB
  have he' : e ∈ integralFlagTransports V.label (V.Q z) (V.Q z) C B :=
    ⟨hI e he, hQ e he, fun p => (hflag p).symm⟩
  have hfix := hnear hC (hpol hB) he'
  exact fun p => (hflag p).trans (hfix.2.2 p)

end ZilberPink.Coordinates.Variation
