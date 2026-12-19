import ZilberPink.DirichletIterationStep
import Mathlib.Topology.TietzeExtension

/-!
# Simultaneous comparison with the whole-energy infimum
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Matrix Cut Hermitian MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] [Nonempty Ω] {b : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat b} {U W : Set ℂ} {B : Deformation U}
    {M : ℝ} {e : ℂ → ℝ}

private theorem extend_continuous {V : Set ℂ} {f : ℂ → ℝ} (hv : IsClosed V) (hf : ContinuousOn f V) :
    ∃ g : ℂ → ℝ, Continuous g ∧ EqOn g f V := by
  let G : C(V,ℝ) := ⟨fun x => f x,continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨g,hg⟩ := G.exists_extension hv.isClosedEmbedding_subtypeVal
  exact ⟨g,g.continuous,fun x hx => DFunLike.congr_fun hg ⟨x,hx⟩⟩

theorem approxSteps_of_seeds (ho : IsOpen U) (hW : IsCompact W) (hw : W ⊆ U)
    (he : ∀ t ∈ W, e t = 16*wholeEnergy (B.covers X t) ρ)
    (h : ∀ ε > (0:ℝ), Nonempty (Seed B X ρ W e ε M)) (c : ℂ) : ApproxSteps W e c := by
  let A := (|M|+volume.real W)*Real.exp (1+2*‖c‖^2)
  obtain ⟨r,hr,hV⟩ := hW.exists_cthickening_subset_open ho hw
  let V := cthickening r W
  have hWV : W ⊆ V := self_subset_cthickening _
  refine ⟨2*A+volume.real W,fun ε hε => ?_⟩
  obtain ⟨D⟩ := h ε hε
  obtain ⟨s,hs,hd,hb,hstep,hstep'⟩ := D.mesh ho hW hr hV hε c
  let P := D.packet.iterate hd
  let R := fun j => (P j).price Deformation.still
  let T := fun j x => (P j).price B x + D.τ
  have hR (j : ℕ) : Continuous (R j) := continuousOn_univ.mp
    ((P j).continuousOn_price Deformation.still D.compact D.inside D.null isOpen_univ)
  have hT (j : ℕ) : ContinuousOn (T j) V :=
    (((P j).continuousOn_price B D.compact D.inside D.null ho).mono hV).add continuousOn_const
  choose G hG heq using fun j => extend_continuous hW.cthickening.isClosed (hT j)
  have hgi (j : ℕ) : IntegrableOn (G j) W := (hG j).continuousOn.integrableOn_compact hW
  refine ⟨s,hs,G,fun j => ⟨hG j,fun x hx => ?_⟩,?_,fun j hj => ⟨?_,fun x hx => ?_⟩⟩
  · rw [heq j (hWV hx)]
    exact D.lower he hd j hx
  · exact (setIntegral_congr_fun hW.isClosed.measurableSet
      (fun x hx => congrArg (fun y => y-e x) (heq 0 (hWV hx)))).le.trans D.initial
  · have hm : (∫ t in W, R j t) ≤ A := iterate_mass hW hR D.mass hstep' hj
    have hri := ((hR j).continuousOn.integrableOn_compact hW (μ := volume)).const_mul 2
    have hci := integrableOn_const (C := (1:ℝ)) hW.measure_ne_top (μ := volume)
    calc
      _ ≤ ∫ t in W, 2*R j t + 1 := setIntegral_mono_on (hgi j) (hri.add hci) hW.isClosed.measurableSet
        (fun t ht => (heq j (hWV ht)).le.trans (add_le_add ((P j).price_le B D.compact D.inside t) D.bounds.2))
      _ = 2*(∫ t in W, R j t) + volume.real W := by
        rw [integral_add hri hci,integral_const_mul,setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ _ := by linarith only [hm]
  have hsum : step c (G j) (s,x) = step c (T j) (s,x) := by
    rw [step_sum,step_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (mass c s i * ·) (heq j ((hb x hx).2.2.2 i))
  rw [hsum,heq (j+1) (hWV hx)]
  change _ + D.τ ≤ step c (fun y => (P j).price B y + D.τ) (s,x) + _
  rw [shift_step]
  have hl : D.τ ≤ (1+2*‖c‖^2*(s^2/4))*D.τ :=
    le_mul_of_one_le_left D.bounds.1 (le_add_of_nonneg_right (by positivity))
  exact (add_le_add (hstep j x hx) hl).trans_eq (add_right_comm ..)

end
end ZilberPink.Energy.Dirichlet.Weighted
