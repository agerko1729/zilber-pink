import ZilberPink.ZVGradient
import ZilberPink.ZVLocal
import ZilberPink.YGSublevel

/-!
# Motion criteria on a parameter covering

Each chart may use a different reference group. Its energy
germ must agree with the indicated infima. Smooth motions
give local regularity, and infinitesimal Beltrami estimates
give the density bound used in the cutoff argument.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter Hermitian Cut Function MeasureTheory
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
  {F : Ω → Type*} {Θ : Ω → ℂ → Type*} [∀ x, Group (F x)] [∀ x t, TopologicalSpace (Θ x t)]
  {Z : ∀ x t, FlatCover (F x) (Θ x t)} {r : ℕ} {σ : ∀ x, F x →* Mat r}

theorem regular_of_local_motions
    (he : ∀ x, e ∘ (A.chart x).lift =ᶠ[𝓝 (A.proj x)] fun t => wholeEnergy (Z x t) (σ x))
    (hne : ∀ x, (wholeValues (Z x (A.proj x)) (σ x)).Nonempty)
    (h : ∀ x, ∃ (f : ℂ → ℂ → ℂ) (K : Set ℂ), IsCompact K ∧
      (∀ z ∈ K, ContDiffAt ℝ 2 (uncurry f) (A.proj x,z)) ∧
      (∀ᶠ t in 𝓝 (A.proj x), ∀ z ∉ K, f t z = z) ∧ f (A.proj x) = id ∧
      ∀ᶠ t in 𝓝 (A.proj x), ∃ φ : MarkedMotion (Z x (A.proj x)) (Z x t),
        EqOn φ.forward.base (f t) (Z x (A.proj x)).base) : A.Regular e := by
  intro i z hz
  let T := A.chart i
  let x := T.lift z
  obtain ⟨f,K,hK,hf,hfix,hid,hm⟩ := h x
  obtain ⟨S,hS,L,_,hL,_⟩ := locally_lipschitz_of_smooth_motion (hne x) hK hf hfix hid hm
  have hEq := ((T.agree (A.chart x) (T.mem hz) (A.mem x)).fun_comp e).trans (he x)
  have hx : A.proj x = z := T.proj z hz
  have hW := inter_mem hS hEq
  rw [hx] at hW
  refine ⟨36*‖wholeEnergy (Z x (A.proj x)) (σ x)‖₊*L,_,nhdsWithin_le_nhds hW,fun u hu v hv => ?_⟩
  change edist ((e ∘ T.lift) u) ((e ∘ T.lift) v) ≤ _
  rw [hu.2,hv.2]
  exact hL hu.1 hv.1

theorem gradientBound_of_local_motions [MeasurableSpace Ω] {μ : Measure Ω} {ρ : ℂ → ℝ}
    (he : ∀ x, e ∘ (A.chart x).lift =ᶠ[𝓝 (A.proj x)] fun t => wholeEnergy (Z x t) (σ x))
    (hne : ∀ x, (wholeValues (Z x (A.proj x)) (σ x)).Nonempty)
    (hp : ∀ x, 0 < e x) (hρ : ∀ x, 0 ≤ ρ (A.proj x))
    (h : ∀ x R, ρ (A.proj x)/2 < R → ∀ᶠ t in 𝓝 (A.proj x),
      ∃ φ : MarkedMotion (Z x (A.proj x)) (Z x t), φ.forward.BeltramiBound (R*dist t (A.proj x))) :
    A.GradientBound μ e ρ := by
  refine fun _ _ => Eventually.of_forall fun x => ?_
  have hy := (he x).eq_of_nhds
  simp only [comp_apply,(A.chart x).recover (A.mem x)] at hy
  have hh := norm_log_derivative_of_motion (hne x) (hy ▸ hp x) (div_nonneg (hρ x) (by norm_num)) (h x)
  have he' : (Real.log ∘ e) ∘ (A.chart x).lift =ᶠ[𝓝 (A.proj x)]
      fun t => Real.log (wholeEnergy (Z x t) (σ x)) := (he x).fun_comp Real.log
  rw [diff,he'.fderiv_eq]
  linarith

end ZilberPink.Energy.PlaneAtlas
