import ZilberPink.DirichletHarmonicPair
import ZilberPink.DirichletHarmonicMetric

/-!
# A harmonic solution attains the Dirichlet infimum

It suffices to compare with global C¹ competitors. The
collar approximation then gives minimality for all trials.
-/

namespace ZilberPink.Energy.Dirichlet.HarmonicMetric

open Matrix Set Filter Hermitian MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {S : Set ℂ}
    (H : HarmonicMetric X ρ S) (K : FlatMetric X ρ)

private theorem flat_sheet (L : Sheet X) {z : ℂ} (hz : z ∈ L.region) :
    ContDiffAt ℝ 1 (K.value ∘ L.lift) z ∧ Hermitian.density (K.value ∘ L.lift) z = K.baseDensity z := by
  have h := K.local_lift L.lift ((L.cont z hz).continuousAt (L.open_region.mem_nhds hz))
    ((L.open_region.eventually_mem hz).mono L.proj)
  exact ⟨(flatSmooth_iff _ _).mp h.1,h.2⟩

private def pair (L : ℂ → Sheet X) (hL : ∀ z ∈ X.base, z ∈ (L z).region)
    (hc : IsClosed S) (hs : S ⊆ X.base) (hb : H.trial.Boundary K) : Comparison.Pair r S where
  H z := H.value ∘ (L z).lift
  K z := K.value ∘ (L z).lift
  metric z hz := H.metric _ _ hz (hL z (hs hz))
  smooth z hz := (flat_sheet K (L z) (hL z (hs hz))).1
  positive _ _ := .of_forall fun _ => K.pos _
  transition z hz := by
    filter_upwards [(L z).open_region.eventually_mem (hL z (hs hz)),X.open_base.eventually_mem (hs hz)]
      with y hy he
    obtain ⟨a,ha⟩ := change_sheet hy (hL y he)
    refine ⟨ρ a,unit_rep ρ a,?_,?_⟩
    · filter_upwards [ha] with w hw
      simp only [Function.comp_apply,hw,H.equivariant,pull_apply]
    filter_upwards [ha] with w hw
    simp only [Function.comp_apply,hw,K.equivariant,pull_apply]
  boundary z hz := hb _ (((L z).proj _ (hL z (hs (hc.frontier_subset hz)))).symm ▸ hz)
  harmonic z hz := H.harmonic _ _ hz (hL z (hs (interior_subset hz)))

theorem energy_le [Nonempty Ω] (hc : IsCompact S) (hs : S ⊆ X.base) (hn : volume (frontier S) = 0)
    (hb : H.trial.Boundary K) : H.trial.energy ≤ K.total S := by
  obtain ⟨L,hL⟩ := exists_center_sheets X
  let P := pair H K L hL hc.isClosed hs hb
  have he : 0 ≤ ∫ z in S, K.baseDensity z - H.trial.baseDensity z := by
    refine (P.energy_nonneg hc hn).trans_eq (integral_congr_ae ?_)
    filter_upwards [Trial.interior_ae hc hn] with z hz
    have ht := hL z (hs (interior_subset hz))
    exact congrArg₂ (· - ·) (flat_sheet K _ ht).2 (H.trial.density_sheet _ K hc hz ht).symm
  have hi := (Trial.patched_tendsto hc hs hb hn (show ∀ n : ℕ, 0 < 1 / ((n:ℝ)+1) by intro n; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat).1
  rw [integral_sub (K.integrableOn hc hs) hi] at he
  exact sub_nonneg.mp he

theorem minimum [Nonempty Ω] (hc : IsCompact S) (hs : S ⊆ X.base) (hn : volume (frontier S) = 0)
    (hb : H.trial.Boundary K) : H.trial.energy = boundaryEnergy K S := by
  apply Trial.energy_eq_of_minimum hc hs hn hb
  intro M U _ hu he
  apply H.energy_le M hc hs hn
  exact fun p hp => (hb p hp).trans (he p (fun h => hp.2 (hu h))).symm

end
end ZilberPink.Energy.Dirichlet.HarmonicMetric
