import ZilberPink.DirichletBochner
import ZilberPink.DirichletBochnerMaximum
import ZilberPink.DirichletHarmonicMetric

/-!
# The boundary gradient bound on a flat cover
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Hermitian Set
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

theorem Smooth.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E} {z : ℂ}
    (hf : Smooth f z) (he : g =ᶠ[𝓝 z] f) : Smooth g z := by
  filter_upwards [hf,eventually_eventually_nhds.mpr he] with y hy hh
  exact hy.congr_of_eventuallyEq hh

namespace HarmonicMetric

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {S : Set ℂ} (H : HarmonicMetric X ρ S)

theorem gradient_bound [Nonempty Ω] (hc : IsCompact S) (hs : S ⊆ X.base) {b : ℝ}
    (hb : ∀ (L : Sheet X) z, z ∈ frontier S → z ∈ L.region → Hermitian.density (H.value ∘ L.lift) z ≤ b) :
    ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → Hermitian.density (H.value ∘ L.lift) z ≤ b := by
  obtain ⟨T,hT⟩ := exists_center_sheets X
  let f := fun z => Hermitian.density (H.value ∘ (T z).lift) z
  have he (L : Sheet X) (z : ℂ) (hz : z ∈ S) (hl : z ∈ L.region) :
      f =ᶠ[𝓝 z] Hermitian.density (H.value ∘ L.lift) := by
    filter_upwards [(H.metric L z hz hl).near,L.open_region.eventually_mem hl,X.open_base.eventually_mem (hs hz)]
      with y hy hL hX
    obtain ⟨a,ha⟩ := change_sheet hL (hT y hX)
    have hh : H.value ∘ (T y).lift =ᶠ[𝓝 y] pull (ρ a) ∘ H.value ∘ L.lift := by
      filter_upwards [ha] with w hw
      simp only [Function.comp_apply,hw,H.equivariant,pull_apply]
    exact (Hermitian.density_congr hh).trans (Hermitian.density_pull (unit_rep ρ a) hy.positive.self_of_nhds hy.smooth.diff)
  have hf (z : ℂ) (hz : z ∈ S) : Smooth f z :=
    (H.metric (T z) z hz (hT z (hs hz))).hermitianDensity.congr (he (T z) z hz (hT z (hs hz)))
  have hd (z : ℂ) (hz : z ∈ interior S) : 0 ≤ Weak.lap f z := by
    have ht := interior_subset hz
    have hu := hT z (hs ht)
    rw [lap_congr (he (T z) z ht hu)]
    refine lap_density_nonneg (H.metric (T z) z ht hu) ?_
    filter_upwards [isOpen_interior.eventually_mem hz,(T z).open_region.eventually_mem hu] with y hy hly
    exact H.harmonic _ _ hy hly
  have h := weak_maximum hc (fun z hz => (hf z hz).at.continuousAt.continuousWithinAt)
    (fun z hz => hb (T z) z hz (hT z (hs (hc.isClosed.frontier_subset hz))))
    (fun z hz _ => ⟨hf z (interior_subset hz), hd z hz⟩)
  exact fun L z hz hl => (he L z hz hl).eq_of_nhds.symm.le.trans (h z hz)

end HarmonicMetric
end
end ZilberPink.Energy.Dirichlet
