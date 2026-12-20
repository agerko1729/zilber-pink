import ZilberPink.PlaneVariationGauge

/-! Regular singularities with normalized characteristic exponents in local frames. -/

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Filter Matrix HodgeMinors Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)

theorem residue_finite {p : ℂ} (hp : p ∈ P) :
    let q : Pole P := some ⟨p,hp⟩
    ResidueFrame F.connection p (F.gauge (.inr q)) (turn⁻¹ • (V.endBasis hf q).G.D.L) := by
  let q : Pole P := some ⟨p,hp⟩
  have hc : p ∈ V.logChart P f (.inr q) := Pole.center hp
  have he := (q.opened.eventually_mem (show p ∈ q.region from hc)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
  refine ⟨(frobenius_analytic (F.gauge_analytic hc)).meromorphicAt,
    (frobenius_analytic (F.reverse_analytic hc)).meromorphicAt.congr
      (he.mono fun _ hz => (F.gauge_inv (i := .inr q) hz).symm),?_⟩
  filter_upwards [he,eventually_off P p,self_mem_nhdsWithin] with z hz ht hn
  have hr : q.rate z = (z-p)⁻¹ * turn⁻¹ := Pole.rate_finite ⟨p,hp⟩ hn
  refine ⟨F.gauge_det (i := .inr q) hz,?_⟩
  rw [smul_smul,← hr]
  exact F.gauge_equation hz ht

theorem residue_infinity :
    ResidueFrame (atInfinity F.connection) 0 (fun t => F.gauge (.inr none) t⁻¹)
      (turn⁻¹ • (V.endBasis hf none).G.D.L) := by
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), t⁻¹ ∈ Pole.region (none : Pole P) ∧ t⁻¹ ∉ P :=
    Pole.near_back (none : Pole P)
  have hm : MeromorphicAt (fun t : ℂ => F.reverse (.inr none) t⁻¹) 0 := meromorphic_entries F.mero_inv
  refine ⟨meromorphic_entries F.mero,hm.congr (he.mono fun _ hz => (F.gauge_inv (i := .inr none) hz.1).symm),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hn
  refine ⟨F.gauge_det (i := .inr none) ht.1,?_⟩
  apply ((F.gauge_equation ht.1 ht.2).scomp t (hasDerivAt_inv hn)).congr_deriv
  have hh : -(t^2)⁻¹ * (-t * turn⁻¹) = t⁻¹ * turn⁻¹ := by field_simp [hn,turn_ne]
  simp only [Pole.rate_infinity P (inv_ne_zero hn),inv_inv,smul_sub,smul_mul_assoc,mul_smul_comm,
    smul_smul,atInfinity,sub_zero,hh]

theorem logarithmicEnds : LogarithmicEnds P F.connection :=
  ⟨fun _ hp => (F.residue_finite hp).logFrameAt,F.residue_infinity.logFrameAt⟩

theorem regular : Fuchsian.Regular P F.connection :=
  regular_of_power_bounds (fun _ hz => F.analytic_connection hz)
    (fun _ hp => powerBoundAt_of_meromorphic (F.residue_finite hp).meromorphic)
    F.residue_infinity.powerBoundInfinity

end
end ZilberPink.Coordinates.PlaneVariation.Global
