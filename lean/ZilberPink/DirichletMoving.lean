import ZilberPink.DirichletLocalSign
import ZilberPink.DirichletInjective
import ZilberPink.DirichletMinimum

/-!
# From smooth minimizing metrics to the variation inequality

Local minimality tests the conformal energy at the center.
The Beltrami coefficient and the field equation are derived.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {t : ℂ} {K : Set ℂ}

theorem stationaryAt_of_minimizing_motion (hk : IsCompact K) (hb : volume (frontier K) = 0)
    {g : Point → ℂ} (hg : ∀ z ∈ K, MotionGerm g t z)
    {H : ℂ → Point → Mat r}
    (hh : ∀ z ∈ K, MetricGerm (H z) (t,z))
    (hc : ∀ z ∈ K, ∀ᶠ y in 𝓝 (t,z), ∃ A B : Mat r, IsUnit A.det ∧ IsUnit B.det ∧
      H y.2 =ᶠ[𝓝 y] change A B (H z))
    (hm : ∀ z ∈ interior K, LocalMinimum (fun w => H z (t,w)) z)
    (hfix : ∀ z ∈ frontier K, ∀ᶠ s in 𝓝 t, H z (s,z) = H z (t,z))
    {D : ℂ → ℂ → ℝ}
    (hd : ∀ᶠ s in 𝓝 t, ∀ z ∈ K, ∃ F : ℂ → Mat r, MetricGerm F (g (s,z)) ∧
      D s (g (s,z)) = Hermitian.density F (g (s,z)) ∧
      (fun y => H z (s,y)) =ᶠ[𝓝 z] fun y => F (g (s,y))) :
    StationaryAt (fun s => ∫ y in (fun z => g (s,z)) '' K, D s y) t := by
  let P : Family r K t := {
    H := H
    μ := coefficient g
    compact := hk
    null := hb
    metric := hh
    beltrami := fun z hz => (hg z hz).centered
    transition := hc
    harmonic := fun z hz => harmonic_of_localMinimum (hh z (interior_subset hz)) (hm z hz)
    boundary := hfix }
  apply P.stationaryAt_moving
  have he : ∀ᶠ s in 𝓝 t, ∀ z ∈ K,
      let L := fderiv ℝ (fun y => g (s,y)) z
      DifferentiableAt ℝ (fun y => g (s,y)) z ∧ 0 < L.det ∧
      Dilatation.antiCoeff L = coefficient g (s,z) * Dilatation.linearCoeff L := by
    apply hk.eventually_forall_of_forall_eventually
    exact fun z hz => (hg z hz).geometry
  filter_upwards [he,hd,injective_motion hk hg] with s hs hD hi
  exact ⟨hi,fun z hz => ⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2,hD z hz⟩⟩

end
end ZilberPink.Energy.Dirichlet
