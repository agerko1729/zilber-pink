import ZilberPink.RigidDataGauge
import ZilberPink.BelyiInclusion
import ZilberPink.IntegralGeneric

/-!
# Preserving integral returns after inserting a deleted ordinary point
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
variable {A B : ℂ → Mat r} {D : Finset ℂ} {M : Mat r}

private theorem carry {v : punctured P} {u : punctured D} (γ : Path v v) (δ : Path u u)
    (he : ∀ t, (γ t).val = (δ t).val)
    (ha : ∀ t, ∀ᶠ z in 𝓝 (δ t).val, A z = B z)
    {f : unitInterval → Mat r} (hf : Along (LinearAt A) γ f) : Along (LinearAt B) δ f := by
  intro t
  obtain ⟨F,hF,h⟩ := hf t
  simp only [he] at hF h
  refine ⟨F,?_,h⟩
  filter_upwards [hF,ha t] with z hz he
  unfold LinearAt at hz ⊢
  rwa [he] at hz

theorem restrict_integral (h : IntegralSystem P A x M) (hp : P ⊆ D) (he : ∀ z ∉ D, A z = B z) :
    IntegralSystem D B x M := by
  rintro Y ⟨hx,_,γ,f,hf,h₀,h₁⟩
  let g := fun z : punctured D => (⟨z.val,fun h => z.property (hp h)⟩ : punctured P)
  have hc : Continuous g := continuous_subtype_val.subtype_mk _
  let δ := γ.map hc
  have ht := carry γ δ (fun _ => rfl)
    (fun t => ((isOpen_punctured D).eventually_mem (γ t).property).mono fun z hz => (he z hz).symm) hf
  exact h _ ⟨_,_,δ,f,ht,h₀,h₁⟩

/-- The radius is independent of the differential equation. It encloses
the trajectories of a finite generating set of loops in the original line. -/
theorem exists_integral_radius (z : punctured P) :
    ∃ R : ℝ, ∀ u : ℂ, R < ‖u‖ → ∀ (A B : ℂ → Mat r) (M : Mat r), M.det ≠ 0 →
      AnalyticOnNhd ℂ A (punctured P) → (∀ t ∉ insert u P, A t = B t) →
      IntegralSystem (insert u P) B z.val M → IntegralSystem P A z.val M := by
  obtain ⟨S,hS,hg⟩ := exists_generating_loops P z
  letI := hS.fintype
  let L (γ : S) := range (fun t => ‖(γ.val t).val‖)
  have hc (γ : S) : IsCompact (L γ) :=
    isCompact_range ((continuous_subtype_val.comp γ.val.continuous).norm)
  obtain ⟨R,hR⟩ := (isCompact_iUnion hc).bddAbove
  refine ⟨max R ‖z.val‖,fun u hu A B M hM hA he hI => ?_⟩
  have hx : z.val ∉ insert u P := by
    rw [Finset.mem_insert,not_or]
    exact ⟨fun h => (lt_irrefl _ (h ▸ (le_max_right _ _).trans_lt hu)),z.property⟩
  let v : punctured (insert u P) := ⟨z.val,hx⟩
  let Γ := (rational_GL (r:=r)).integralPoints
  have hi : Returns (punctured P) A z.val M Γ := by
    refine returns_of_generates hA hg hM fun γ hγ => ?_
    have ht (t) : (γ t).val ∉ insert u P := by
      have hp := hR (mem_iUnion_of_mem (⟨γ,hγ⟩ : S) (mem_range_self t : ‖(γ t).val‖ ∈ L ⟨γ,hγ⟩))
      rw [Finset.mem_insert,not_or]
      exact ⟨fun h => lt_irrefl _ (h ▸ hp.trans_lt ((le_max_left _ _).trans_lt hu)),(γ t).property⟩
    let δ : Path v v :=
      { toFun t := ⟨(γ t).val,ht t⟩
        continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun t : punctured P => t.val) γ.source)
        target' := Subtype.ext (congrArg (fun t : punctured P => t.val) γ.target) }
    obtain ⟨f,hf,h₀,h₁⟩ := (linearTable hA).transport.continuation γ M
    have hf' := carry γ δ (fun _ => rfl)
      (fun t => ((isOpen_punctured _).eventually_mem (δ t).property).mono he) hf
    obtain ⟨g,hg,hg'⟩ := hI _ ⟨hx,hx,δ,f,hf',h₀,h₁⟩
    exact ⟨g,⟨hg,g.det_left_ne_zero⟩,by
      rw [returnMatrix_eq_transport hA,hg',nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hM)]⟩
  intro Y hY
  obtain ⟨g,hg,he⟩ := hi _ hY
  exact ⟨g,hg.1,he⟩

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
