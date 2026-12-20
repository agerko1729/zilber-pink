import ZilberPink.IntegralCentersRecover
import ZilberPink.BoundaryFamilyPull

/-!
# Approximation of a marked integral system admitting an arithmetic gauge
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

theorem IntegralSystem.pull_horizontal {A B F : ℂ → Mat r} {L M : Mat r} (h : IntegralSystem P B x M)
    (hF : Horizontal P A B F) (hn : (F x).det ≠ 0) (he : F x * L = M) : IntegralSystem P A x L := by
  intro Y hY
  have hp : IsOpen (punctured P) := P.finite_toSet.isClosed.isOpen_compl
  have ht := hY.compare hp hF
  rw [he] at ht
  obtain ⟨g,hg,hg'⟩ := h _ ht
  refine ⟨g,hg,?_⟩
  rw [← he,mul_assoc] at hg'
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)).mul_left_cancel hg'

/-- Keep the relations on the base tuple, and move the marking using a
horizontal gauge. Its entries at the ordinary point can be transcendental. -/
theorem IntegralAt.approx_of_gauge (hi : IntegralAt W v x y) (hx : x ∉ P)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hv : ∀ u, Specialization.Specializes (base h r y) u → punctures v u = P)
    (hd : scalarPart (basis W (base h r y)) = polePolynomial P)
    (hg : HasGauge P (coeff W (base h r y)) x) :
    ∃ᶠ z in 𝓝 y, Specialization.Specializes (base h r y) (base h r z) ∧ IntegralAt W v x z ∧
      ∀ i, IsAlgebraic ℚ (base h r z i) := by
  let A := coeff W (base h r y)
  have hA : AnalyticOnNhd ℂ A (punctured P) := fun _ ht =>
    (analytic_system hd ht).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  let M := FrameTuple.matrix h r y
  have hM : IntegralSystem P A x M := by
    unfold IntegralAt at hi
    rwa [hv _ (fun _ h => h)] at hi
  obtain ⟨B,Q,T,b,e,hB,hQ,hb,hF,hn⟩ := hg
  obtain ⟨k,s,π,Z,U,hπ,hZ,hU⟩ := enlarge_aux y Q T
  let F := fun t => overPoles P e (atBase U t)
  rw [← hU] at hn hF
  rw [← hZ] at hQ hb
  change (F s x).det ≠ 0 at hn
  let Y := F s x * M
  have hY : IntegralSystem P B x Y := by
    refine hM.pull_horizontal (hF.inverse (horizontal_det hA hB hF ⟨x,hx⟩ hn)) ?_ ?_
    · exact (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hn)).ne_zero
    exact nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)
  let K := fun t => (F t x)⁻¹ * Y
  have hK : K s = M := nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)
  have hc : Continuous (fun t => F t x) := continuous_marked U P e x
  have hk : ContinuousAt K s := ((FormCorrection.inv_at hn).comp_of_eq hc.continuousAt rfl).mul continuousAt_const
  have hf := (continuousAt_reframe π hk).tendsto
  rw [← reframe_center hπ hK] at hf
  have he (t) : coeff (embed π W) t = coeff W (base h r (t ∘ π)) := by
    funext z
    rw [coeff,basis_embed,coeff]
  have hs : scalarPart (basis (embed π W) s) = polePolynomial P := by rwa [basis_embed,hπ]
  have h₀ : Horizontal P (coeff (embed π W) s) B (F s) := by rwa [he,hπ]
  intro hn'
  obtain ⟨t,⟨ht,hn'⟩,ha,hsp⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense s) _
    ((hc.matrix_det.continuousAt.eventually_ne hn).and (hf.eventually hn'))
  have hv' := specializes_base (specializes_proj π hsp)
  rw [hπ] at hv'
  have hh := (transfer_gauge hsp hp hs hQ hb h₀).2
  rw [he] at hh
  simp only [reframe,base_pack,IntegralAt,matrix_pack,hv _ hv'] at hn'
  exact hn' ⟨hv',hY.pull_horizontal hh ht (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)),fun _ => ha _⟩

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
