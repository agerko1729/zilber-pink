import ZilberPink.NPProjection
import ZilberPink.NPFiberMax
import ZilberPink.ConeHypersurface
import ZilberPink.NBMaximum

/-!
# Attaining a global maximum on a quasi-projective variety

The fiber maximum is constant on the principal open, by
testing affine lines meeting that open. Every point of the
subvariety is a classical limit of points in these fibers.
Smoothness and compactness are unnecessary for attainment.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {u : X → ℝ}

theorem NormalizationOpen.constant_maximum {d : ℕ} {Y : Subvariety X} (A : M.NormalizationOpen Y d)
    {v : Vec d → ℝ} (hv : ∀ t, MvPolynomial.eval t A.p ≠ 0 → IsGreatest (u '' A.fiber t) (v t))
    (hc : Continuous (u ∘ M.value)) (hb : ∃ C, ∀ x ∈ (Y : Set X), u x ≤ C)
    (hm : M.PlotMaximum (Y : Set X) u) {x y : Vec d}
    (hx : MvPolynomial.eval x A.p ≠ 0) (hy : MvPolynomial.eval y A.p ≠ 0) : v x = v y := by
  classical
  let L := fun z : ℂ => x + z • (y - x)
  have ha (z) : AnalyticAt ℂ L z := analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)
  have h₀ : L 0 = x := by simp [L]
  have h₁ : L 1 = y := by simp [L]
  obtain ⟨p, hp⟩ := Cone.line_polynomial A.p x (y - x)
  change ∀ z, p.eval z = MvPolynomial.eval (L z) A.p at hp
  have hn : p ≠ 0 := by intro he; apply hx; rw [← h₀, ← hp, he, Polynomial.eval_zero]
  let D := p.roots.toFinset
  have hd (z) : z ∉ D ↔ MvPolynomial.eval (L z) A.p ≠ 0 := by
    simp only [D, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def, hp]
  have hi : 0 ∉ D := (hd 0).mpr (h₀.symm ▸ hx)
  have hj : 1 ∉ D := (hd 1).mpr (h₁.symm ▸ hy)
  have hh : (v ∘ L) 0 = (v ∘ L) 1 := by
    refine constant_on_punctured_line ?_ ?_ ?_ hi hj
    · exact fun z hz => (A.continuousAt_maximum hv hc ((hd z).mp hz)).comp (ha z).continuousAt
    · obtain ⟨C, hC⟩ := hb
      refine ⟨C, fun z hz => ?_⟩
      obtain ⟨a, ha, he⟩ := (hv _ ((hd z).mp hz)).1
      rw [Function.comp_apply, ← he]
      exact hC a (A.lands _ ha)
    · exact fun z hz b hba hmx => A.curve_maximum hv hm (ha z) ((hd z).mp hz) hba hmx
  simpa only [Function.comp_apply, h₀, h₁] using hh

variable (M)

theorem exists_maximum_on_of_plot_max (Y : Subvariety X) (hc : Continuous (u ∘ M.value))
    (hb : ∃ C, ∀ x ∈ (Y : Set X), u x ≤ C) (hm : M.PlotMaximum (Y : Set X) u) :
    ∃ x ∈ (Y : Set X), ∀ y ∈ (Y : Set X), u y ≤ u x := by
  obtain ⟨d, ⟨A⟩⟩ := M.exists_normalizationOpen Y
  obtain ⟨v, hv⟩ := A.exists_fiberMaximum u
  obtain ⟨t, ht⟩ := (PrimeChart.frequently_eval_ne A.nonzero 0).exists
  obtain ⟨x, hx, he⟩ := (hv t ht).1
  refine ⟨x, A.lands t hx, fun y hy => ?_⟩
  have hsub : M.value ⁻¹' {z | ∃ w, MvPolynomial.eval w A.p ≠ 0 ∧ z ∈ A.fiber w} ⊆
      {z | (u ∘ M.value) z ≤ u x} := by
    rintro z ⟨w, hw, hz⟩
    change u (M.value z) ≤ u x
    rw [he, A.constant_maximum hv hc hb hm ht hw]
    exact (hv w hw).2 ⟨_, hz, rfl⟩
  exact closure_minimal hsub (isClosed_le hc continuous_const) (A.dense (show M.point y ∈ M.value ⁻¹' (Y : Set X) from hy))

theorem exists_maximum_of_plot_max [IrreducibleSpace X] (hc : Continuous (u ∘ M.value)) (hb : ∃ C, ∀ x, u x ≤ C)
    (hm : ∀ f : Vec 1 → X, M.Plot f → ∀ b : Vec 1 → ℂ, AnalyticAt ℂ b 0 →
      IsLocalMax (fun t => u (f t) + (b t).re) 0 → ∀ᶠ t in 𝓝 0, u (f t) + (b t).re = u (f 0) + (b 0).re) :
    ∃ x, ∀ y, u y ≤ u x := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨x, _, hx⟩ := M.exists_maximum_on_of_plot_max (whole X) hc ⟨C, fun x _ => hC x⟩ (fun f hf _ => hm f hf)
  exact ⟨x, fun y => hx y (mem_univ y)⟩

end ZilberPink.Coordinates.ProjectiveModel
