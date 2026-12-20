import ZilberPink.PrescribedDisk

/-!
# Uniformity with bounded projection degree and puncture count
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric

theorem uniform_disk (n m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ C : PrescribedCurve n, C.complexity ≤ m → finrank ℚ C.J ≤ b →
        (∀ p ∈ insert C.pole C.eqs, p ∈ tests (Fin (n+1)) b) →
        ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
        ∀ z ∈ C.base ∩ Locus.positive Q, C.HasDisk k ε τ Q z := by
  by_contra! h
  let e := fun a : ℕ => (1:ℝ)/(a+1)
  have he (a) : 0 < e a := by unfold e; positivity
  choose k hk b hb C hc hd ht Q hQ z hz hf using fun a => h (e a) (a+1) (he a) (Nat.succ_pos a)
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto k (I : Filter ℕ) atTop := tendsto_atTop.mpr fun t =>
    ((eventually_ge_atTop t).filter_mono hi).mono fun a ha => ha.trans ((Nat.le_succ a).trans (hk a))
  have he' (δ : ℝ) (hd : 0 < δ) : ∀ᶠ a in (I : Filter ℕ), e a ≤ δ := by
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact (ht.mono_left hi).eventually (eventually_le_nhds hd)
  have hh : Subpower I b k := by
    apply (subpower_iff_rpow hu).mpr
    intro δ hd
    filter_upwards [he' δ hd,hu.eventually (eventually_ge_atTop 1)] with a ha hk
    exact (hb a).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) ha)
  have hD : Low I k C := by
    have hT : LowHeightList I k (fun a => insert (C a).pole (C a).eqs) :=
      lowHeightList_of_tests hu hh (.of_forall ht)
    refine ⟨fun f hf => hT f (fun a => (hf a).imp_left Finset.mem_insert_of_mem),
      hT _ (fun a => .inl (Finset.mem_insert_self ..)),fun j => ?_,m,.of_forall hc⟩
    exact (hh j).mono fun a ha => (Nat.pow_le_pow_left (hd a) _).trans ha
  obtain ⟨ε,hε,hr⟩ := hD.eventually_disk hu (lowHeightList_of_tests hu hh (.of_forall hQ)) (.of_forall hz) hτ
  obtain ⟨a,hr,he'⟩ := (hr.and (he' ε hε)).exists
  exact hf a (hr _ (he a) he')

end PrescribedCurve
end
end ZilberPink.Coordinates
