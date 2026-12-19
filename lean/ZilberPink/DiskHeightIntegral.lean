import ZilberPink.DiskHeightCancel
import ZilberPink.DiskHeightSequence

/-!
# Integrating a lower semicontinuous sheet test
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open MeasureTheory Filter FunctionField
variable [CommRing R] {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]
    {P : Distribution n} (A : System P L) (φ : R →+* L)

open scoped Topology
variable (f : (R →+* ℂ) → ℝ)

open scoped Classical in
def total (z : Vec n) : ℝ :=
  if h : Lists (fun x => arch x z) (A.σ z) then ∑ j, f ((h.toMap j).comp φ) else 0

theorem total_eq {z : Vec n} (h : Lists (fun x => arch x z) (A.σ z)) :
    total A φ f z = ∑ j, f ((h.toMap j).comp φ) := dif_pos h

theorem total_bound (h : ∀ σ, f σ ∈ Set.Icc 0 1) (z : Vec n) : ‖total A φ f z‖ ≤ Module.finrank (K n) L := by
  unfold total
  split_ifs with hh
  · rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun j _ => (h _).1))]
    exact (Finset.sum_le_sum (fun j _ => (h ((hh.toMap j).comp φ)).2)).trans_eq (by simp)
  simp

variable [FiniteDimensional (K n) L]

omit [FiniteDimensional (K n) L] in
theorem total_probe (p : Probe R) :
    total A φ (fun σ => p.value (sizes σ)) =ᵐ[P.μ] fun z => test A φ p.D z / p.factor := by
  filter_upwards [A.lists] with z hz
  rw [total_eq _ _ _ hz,test,Finset.sum_div]
  rfl

variable {E : CoeffField} [NumberField E] {e : E →+* R} {i : E} {q : ℕ} {y : Fin q → R} {f}

theorem lower_integral [Countable R] (h : Lower e i y f) :
    Integrable (total A φ f) P.μ ∧ ∀ δ : ℝ, 0 < δ → ∃ p : Probe R, Below f p ∧
      (∫ z, total A φ f z ∂P.μ) / Module.finrank (K n) L - δ <
        (height A φ p.D.num - height A φ p.D.den) / p.factor := by
  obtain ⟨p,hp,hs⟩ := h.sequence
  let d : ℝ := Module.finrank (K n) L
  let v := fun j σ => (p j).value (sizes σ)
  let F := fun j => total A φ (v j)
  have hm j : AEStronglyMeasurable (F j) P.μ :=
    (((test_integrable A φ (p j).D).div_const _).congr (total_probe A φ (p j)).symm).1
  have hb j : ∀ᵐ z ∂P.μ, ‖F j z‖ ≤ d := ae_of_all _ (total_bound A φ _ fun σ =>
    ⟨(hp j σ).1,(hp j σ).2.trans (h.bound σ).2⟩)
  have hl : ∀ᵐ z ∂P.μ, Tendsto (fun j => F j z) atTop (𝓝 (total A φ f z)) := by
    filter_upwards [A.lists] with z hz
    simp only [F,total_eq _ _ _ hz]
    exact tendsto_finsetSum _ (fun j _ => hs _)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => d) hm (integrable_const _) hb hl
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hl) d
    (ae_of_all _ (total_bound A φ _ h.bound)),fun δ hδ => ?_⟩
  obtain ⟨j,hj⟩ := ((hlim.div_const d).eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  refine ⟨p j,hp j,?_⟩
  change (∫ z, total A φ f z ∂P.μ)/d - δ < (∫ z, total A φ (fun σ => (p j).value (sizes σ)) z ∂P.μ)/d at hj
  rw [integral_congr_ae (total_probe A φ (p j)),integral_div,div_right_comm] at hj
  rwa [height_difference]

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
