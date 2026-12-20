import ZilberPink.ADCDescent
import ZilberPink.JointDominanceLoops
import ZilberPink.AAKNeighborhood

/-!
# Descent of a closed graph from its values at algebraic points

Continuity is used for the original function only. No field
automorphism is treated as continuous in the classical topology.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open Set Filter
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (h : M.StableOverAlgebraics)
    {f : X → ℂ} (hf : IsClosed (M.scalarGraph f)) (hc : Continuous (f ∘ M.value))
    (ha : ∀ x, M.AlgebraicPoint x → IsAlgebraic ℚ (f x))

include hf hc ha in
theorem conjugate_eq_of_algebraic_values (σ : ArithmeticAut) : h.conjugateScalar σ f = f := by
  let N := AffineLine.model ∅
  let H := M.stableOverAlgebraics_segre N h AffineLine.stable
  have hu : IsClosed (M.scalarGraph (h.conjugateScalar σ f)) := by
    rw [← h.image_scalarGraph]
    exact (H.act σ).isClosedMap _ hf
  have he (x : X) (hx : M.AlgebraicPoint x) : h.conjugateScalar σ f x = f x := by
    change σ (f ((h.act σ).symm x)) = f x
    rw [← h.act_symm,h.act_of_algebraicPoint σ.symm hx,σ.fix (ha x hx)]
  let a (x : X) : AffineLine.Space ∅ := AffineLine.of (f x) (by simp)
  funext x
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! hn
    exact M.nonzero x (funext hn)
  obtain ⟨y,hy,ht⟩ := h.exists_algebraicPoint_seq M.definedOverAlgebraics_univ (mem_univ x) hj
  have h₁ := M.tendsto_point_of_chart hj (Eventually.of_forall fun i => (hy i).2.1) ht
  have h₂ : Tendsto (N.point ∘ a ∘ y) atTop (𝓝 (N.point (a x))) := by
    apply N.tendsto_point_of_chart (j:=0) (by simp [N]) (Eventually.of_forall fun _ => by simp [N])
    have hv : Tendsto (f ∘ y) atTop (𝓝 (f x)) := (hc.tendsto _).comp h₁
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa only [Function.comp_apply,N,AffineLine.chart_zero,Matrix.cons_val_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1))
    simpa only [Function.comp_def,N,AffineLine.chart_zero,Matrix.cons_val_one,Matrix.cons_val_zero,
      a,AffineLine.coord_of] using hv
  have h₃ := ((M.segrePoints N).continuous.tendsto _).comp (h₁.prodMk_nhds h₂)
  have hv := (hu.preimage (M.segre N).continuous_value).mem_of_tendsto h₃
    (Eventually.of_forall fun i => he (y i) (hy i).2.2)
  exact hv

include h hf hc ha in
theorem scalarGraph_of_algebraic_values : Chow.DefinedOverAlgebraics (M.segre (AffineLine.model ∅)).chow (M.scalarGraph f) :=
  h.scalarGraph_of_countable_conjugates hf ((countable_singleton f).mono
    (by rintro _ ⟨σ,rfl⟩;exact h.conjugate_eq_of_algebraic_values hf hc ha σ))

include hf hc ha in
theorem commutes_of_algebraic_values (σ : ArithmeticAut) (x : X) : f (h.act σ x) = σ (f x) := by
  have he := congrFun (h.conjugate_eq_of_algebraic_values hf hc ha σ) (h.act σ x)
  simpa only [conjugateScalar,Function.comp_apply,Homeomorph.symm_apply_apply] using he.symm

end
end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics
