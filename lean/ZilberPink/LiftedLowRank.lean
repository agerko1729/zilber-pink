import ZilberPink.ChosenPeriodZero
import ZilberPink.LiftedSingular
import ZilberPink.PolarizedGauge
import ZilberPink.VaryingSlice

/-!
# Regularity of the lifted period image in low rank

The polarization equations bound the tangent kernel in
lowering coordinates by one. A varying holomorphic germ
then fills a smooth curve locally. At period rank zero
integral flag transports isolate the central filtration.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter LowerGauge Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) {C : Mat r}

include hQ hI in
theorem regularAt_slice_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
    (hC : C ∈ V.chosenImage hΓ (whole X)) :
    RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C) 1 0 := by
  have hd : C.det ≠ 0 := ((V.mem_chosenImage_iff hΓ _ _).mp hC).1
  have he := V.eventually_step_eq_of_period_zero_chosen hΓ hs hp hQ hI hC
  have ht : Tendsto (fun S : Mat r => C * S) (𝓝 1) (𝓝 C) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun S : Mat r => C * S)).tendsto 1
  refine regularAt_zero ⟨by simp, fun _ _ _ => rfl, by simpa using hC⟩ ?_
  filter_upwards [ht.eventually he] with S h hS
  apply eq_of_lower_step_eq hd hS.1 (by simp) hS.2.1 (fun _ _ _ => rfl)
  simpa only [mul_one] using h hS.2.2

/-- Transport a varying slice germ to any other representative. -/
theorem exists_varying_slice_at (hs : M.Smooth) (hp : 0 < V.data.p (whole X))
    (hC : C ∈ V.chosenImage hΓ (whole X)) :
    ∃ (d : ℕ) (f : Vec d → Mat r), AnalyticAt ℂ f 0 ∧ f 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, f t ∈ flagSlice V.label (V.chosenImage hΓ (whole X)) C) ∧
      ∃ᶠ t in 𝓝 0, f t ≠ 1 := by
  obtain ⟨D, ⟨x, _, hx⟩, rfl⟩ := hC
  obtain ⟨B, d, f, he, ha, h₀, hf, hn⟩ := V.exists_varying_slice hΓ hs hp x
  obtain ⟨g, q, hg, _, hg₀, hq₀, ht, _⟩ :=
    V.biholomorphicAt_flagSlice hΓ (whole X) B.property D.property (he.symm.trans hx)
  have hh : Tendsto f (𝓝 0) (𝓝 1) := by simpa only [h₀] using ha.continuousAt.tendsto
  have h := hf.mp (hh.eventually ht)
  refine ⟨d, g ∘ f, hg.comp_of_eq ha h₀, by simp only [Function.comp_apply, h₀, hg₀],
    h.mono (fun _ hv => hv.1), ?_⟩
  exact (hn.and_eventually h).mono fun _ hv hb =>
    hv.1 (hv.2.2.symm.trans ((congrArg q hb).trans hq₀))

include hQ in
theorem regularAt_slice_low_rank_pos (hs : M.Smooth) (hr : r ≤ 3) (hp : 0 < V.data.p (whole X))
    (hC : C ∈ V.chosenImage hΓ (whole X)) :
    RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C) 1 1 := by
  have hpol := V.chosenImage_polarized hΓ hQ (whole X)
  obtain ⟨hc, D, hd, hstep⟩ := hpol hC
  have he : flagClass V.label Γ ⟨D, hd.basis⟩ = flagClass V.label Γ ⟨C, hc⟩ := by
    refine (flagClass_eq_iff _ _ _ _).mpr ⟨1, Γ.one_mem, fun p => ?_⟩
    change step V.label C p = (1 : Mat r).mulVec '' step V.label D p
    rw [show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id, hstep]
  have hD : D ∈ V.chosenImage hΓ (whole X) := by
    obtain ⟨_, x, hx, γ, e, he', hflag⟩ := (V.mem_chosenImage_iff hΓ _ _).mp hC
    exact (V.mem_chosenImage_iff hΓ _ _).mpr
      ⟨hd.basis, x, hx, γ, e, he', fun p => (hstep p).symm.trans (hflag p)⟩
  apply (V.biholomorphicAt_flagSlice hΓ (whole X) hd.basis hc he).regularAt
  obtain ⟨m, g, hg, hk, ht⟩ := exists_flag_equations hd hr
  obtain ⟨_, f, ha, h₀, hf, hn⟩ := V.exists_varying_slice_at hΓ hs hp hD
  refine regularAt_one hg ?_ hk ha h₀ hf hn
  have he₀ : g 1 = 0 := ht 1 (fun _ _ _ => rfl) (by simpa only [mul_one] using hpol hD)
  exact Eventually.of_forall fun S h => (ht S h.2.1 (hpol h.2.2)).trans he₀.symm

include hQ hI in
theorem regularAt_slice_low_rank (hs : M.Smooth) (hr : r ≤ 3)
    (hC : C ∈ V.chosenImage hΓ (whole X)) :
    RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C) 1 (V.data.p (whole X)).toNat := by
  by_cases he : V.data.p (whole X) = 0
  · rw [he]
    exact V.regularAt_slice_period_zero hΓ hQ hI hs he hC
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  have hp := (V.period_le_domain (whole X)).trans (V.domain_le_one_low_rank hr _)
  have he' : V.data.p (whole X) = 1 := by omega
  rw [he']
  exact V.regularAt_slice_low_rank_pos hΓ hQ hs hr (by omega) hC

include hQ hI in
theorem liftedSingular_empty_low_rank (hs : M.Smooth) (hr : r ≤ 3) :
    V.liftedSingular hΓ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨x, rfl⟩, C, he, hb⟩
  have hc : C.val ∈ V.chosenImage hΓ (whole X) := ⟨C, ⟨x, mem_univ x, he.symm⟩, rfl⟩
  exact hb ⟨_, V.regularAt_slice_low_rank hΓ hQ hI hs hr hc⟩

include hQ hI in
theorem liftedSingular_empty_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0) :
    V.liftedSingular hΓ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨x, rfl⟩, C, he, hb⟩
  have hc : C.val ∈ V.chosenImage hΓ (whole X) := ⟨C, ⟨x, mem_univ x, he.symm⟩, rfl⟩
  exact hb ⟨_, V.regularAt_slice_period_zero hΓ hQ hI hs hp hc⟩

end ZilberPink.Coordinates.Variation