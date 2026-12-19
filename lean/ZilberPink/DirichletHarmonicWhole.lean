import ZilberPink.DirichletHarmonicMinimum

/-!
# A finite-energy harmonic metric realizes the whole energy
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory Hermitian Cut
open scoped Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r}

theorem Trial.energy_congr [Nonempty Ω] {S : Set ℂ} (K : FlatMetric X ρ) (A B : Trial X ρ S)
    (hc : IsCompact S) (hs : S ⊆ X.base) (hn : volume (frontier S) = 0)
    (he : ∀ p, X.z p ∈ interior S → A.value p = B.value p) : A.energy = B.energy := by
  obtain ⟨L,hL⟩ := exists_center_sheets X
  refine integral_congr_ae ?_
  filter_upwards [Trial.interior_ae hc hn] with z hz
  have h := hL z (hs (interior_subset hz))
  rw [A.density_sheet _ K hc hz h,B.density_sheet _ K hc hz h]
  apply Hermitian.density_congr
  filter_upwards [(L z).open_region.eventually_mem h,isOpen_interior.eventually_mem hz] with y hy ht
  exact he _ (((L z).proj y hy).symm ▸ ht)

theorem wholeEnergy_eq_of_harmonic [Nonempty Ω] {P : Finset ℂ} (hP : X.base = (P : Set ℂ)ᶜ)
    (K : FlatMetric X ρ) (hi : IntegrableOn K.baseDensity X.base)
    (hm : ∀ (L : Sheet X) z, z ∈ L.region → MetricGerm (K.value ∘ L.lift) z)
    (hh : ∀ (L : Sheet X) z, z ∈ L.region → tension (K.value ∘ L.lift) z = 0) :
    wholeEnergy X ρ = K.total X.base / 16 := by
  let S := round P 1 1
  have hs : Exhausts S X.base := hP.symm ▸ round_exhausts P 1 zero_lt_one
  have hn (n : ℕ) : volume (frontier (S n)) = 0 := core_null _ _ _
  have he (n : ℕ) : boundaryEnergy K (S n) = K.total (S n) := by
    let M : HarmonicMetric X ρ (S n) :=
      ⟨K.value,K.equivariant,fun L z _ => hm L z,fun L z _ => hh L z⟩
    rw [← M.minimum K (hs.compact n) (hs.inside n) (hn n) (fun _ _ => rfl),← energy_restrict]
    exact Trial.energy_congr K _ _ (hs.compact n) (hs.inside n) (hn n) (fun _ _ => rfl)
  have ht := (boundaryEnergy_tendsto hP hi hs hn).add (hs.tail hi)
  have hw : Tendsto (fun _ : ℕ => K.total X.base) atTop (𝓝 (16 * wholeEnergy X ρ + 0)) := by
    refine ht.congr' (.of_forall fun n => ?_)
    rw [he]
    unfold FlatMetric.total
    rw [setIntegral_diff (hs.compact n).isClosed.measurableSet hi (hs.inside n)]
    abel
  have hl := tendsto_nhds_unique hw tendsto_const_nhds
  linarith only [hl]

end
end ZilberPink.Energy.Dirichlet
