import ZilberPink.MotionGradient
import ZilberPink.MotionCuspUniform

/-!
# Uniform gradient and cutoff estimates on a marked parameter covering
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Cut Hermitian Metric MeasureTheory Cutoff

variable {Ω Y : Type*} [TopologicalSpace Ω] [TopologicalSpace Y] {q r : ℕ}
    {A : PlaneAtlas Ω} {e : Ω → ℝ}

theorem Markings.gradient_uniform [MeasurableSpace Ω] {P : Finset ℂ}
    {D : Punctures (P : Set ℂ)ᶜ Y} (L : Markings D q r A e)
    (B : Cutoff.CuspScale P) (hp : ∀ x, 0 < e x) (μ : Measure Ω) :
    A.GradientBound μ e (fun t => gradientCost q * B.uniformDensity t) := by
  refine fun _ _ => .of_forall fun x => ?_
  let i : Fin q := ⟨0,L.npos⟩
  have h : A.proj x ∉ P := L.center x i ▸ (D.proj (L.label x i)).property
  obtain ⟨T,hT,hm,hd,hv⟩ := B.exists_uniform_disk h
  have hh := L.gradient_disk x (hp x) hT hm hd (norm_pos_iff.mp (hv.symm ▸ B.uniformSpeed_pos h))
  rwa [hv,div_eq_mul_inv] at hh

theorem Markings.with_cutoff [MeasurableSpace Ω] {P : Finset ℂ}
    {D : Punctures (P : Set ℂ)ᶜ Y} (L : Markings D q r A e)
    (B : CuspScale P) (hp : ∀ x, 0 < e x) (μ : Measure Ω) {T : ℝ} (hT : 0 < T) :
    let K := gradientCost q
    let ρ := fun z => K * B.uniformDensity z
    A.Regular e ∧ A.GradientBound μ e ρ ∧
      ∃ ψ, PlanarCutoff (P : Set ℂ)ᶜ (depthRegion P B.ε B.R (2*T)) ψ ρ
        (P.card+1) T (K*(2*Real.pi)) (K^2*(160*P.card)) ∧
        ∀ z ∈ depthRegion P B.ε B.R T, ψ z = 1 :=
  ⟨L.regular P.finite_toSet.isClosed.isOpen_compl,L.gradient_uniform B hp μ,
    B.exists_uniform_cutoff hT (gradientCost_pos L.npos)⟩

end
end ZilberPink.Energy.Motion
