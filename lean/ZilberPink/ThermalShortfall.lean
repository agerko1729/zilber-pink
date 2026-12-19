import ZilberPink.ThermalSectors
import ZilberPink.ThermalChain

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

namespace Sectors
variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Sectors μ I)

theorem bridge_of_boxes
    (hb : ∀ h, 0 < h → ∀ g, 0 < g → ∀ i, Nonempty
      (Boxes g S.tau S.logD ((∫ x, S.arch h i x ∂μ) + S.finitePrice h i) (S.displaced h g i))) :
    S.Bridge := by
  intro h hh g hg i
  obtain ⟨B⟩ := hb h hh g hg i
  exact B.bridge hg S.logD_pos _

variable [IsProbabilityMeasure μ] {h g : ℝ}

theorem int_deficit (hh : 0 < h) (i : I) : Integrable (S.deficit h i) μ :=
  ((integrable_const _).add (((integrable_const _).add S.int_b).const_mul _)).sub (S.int_arch h hh i)

theorem int_normalized (hh : 0 < h) : Integrable (S.normalized h) μ :=
  (S.int_scored h hh).sub (integrable_const _)

/-- The bridge returns half the ordinary log dimension. Only the block
multiplicity remains in the linear temperature term. -/
theorem mean_deficit (hb : S.Bridge) (hh : 0 < h) (hg : 0 < g) (i : I) :
    (∫ x, S.deficit h i x ∂μ) ≤ S.tau/2*S.logQ + S.tau*S.budget + 2*S.margin h g i +
      Real.log 2/(2*g)*S.tau^2*S.logD := by
  have he := hb h hh g hg i
  have hf : S.finitePrice h i ≤ S.geometric h i + S.tau*S.finBudget := S.norm_finite h hh i
  let a := S.geometric h i + S.tau * ((S.logD+S.logQ)/2)
  have hi : Integrable (fun x => a + S.tau*S.b x) μ := (integrable_const a).add (S.int_b.const_mul _)
  have hm : (∫ x, S.deficit h i x ∂μ) = a + S.tau * (∫ x, S.b x ∂μ) - ∫ x, S.arch h i x ∂μ := by
    have hv (x : Ω) : S.deficit h i x = a + S.tau*S.b x - S.arch h i x := by unfold deficit a;ring
    simp_rw [hv]
    rw [integral_sub hi (S.int_arch h hh i),integral_add (integrable_const _) (S.int_b.const_mul _),
      integral_const_mul]
    simp
  rw [hm]
  unfold a budget
  linarith only [he,hf]

theorem finite_hub_error (hb : S.Bridge) (hh : 0 < h) (hg : 0 < g) :
    (∫ x, |S.normalized h x - S.spectrum.height h| ∂μ) ≤
      S.errorBound g + 2*(S.spectrum.height h - S.spectrum.height (h+2*g)) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨i,hi⟩ := S.spectrum.approx (show 0 < h+2*g by linarith) (half_pos he)
  let a := S.spectrum.height h - S.spectrum.gamma h i
  have hf : Integrable (fun x => a + S.deficit h i x) μ :=
    (integrable_const _).add (S.int_deficit hh i)
  have hu : (∫ x, |S.normalized h x - S.spectrum.height h| ∂μ) ≤
      ∫ x, a + S.deficit h i x + S.tau*S.b x ∂μ := by
    apply integral_mono ((S.int_normalized hh).sub (integrable_const _)).abs (hf.add (S.int_b.const_mul _))
    intro x
    obtain ⟨h₁,h₂⟩ := S.projections hh i x
    have hp := mul_nonneg S.tau_pos.le (S.b_pos x)
    change |S.normalized h x - S.spectrum.height h| ≤ a + S.deficit h i x + S.tau*S.b x
    rw [abs_le]
    unfold a
    constructor <;> linarith only [hp,h₁,h₂]
  rw [integral_add hf (S.int_b.const_mul _),integral_add (integrable_const _) (S.int_deficit hh i),
    integral_const_mul] at hu
  simp only [integral_const,probReal_univ,one_smul] at hu
  have hw := S.mean_deficit hb hh hg i
  have hq := mul_nonneg hg.le S.logQ_pos
  have hr : S.tau * (∫ x, S.b x ∂μ) ≤ S.tau*S.budget :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right S.fin_pos) S.tau_pos.le
  unfold errorBound
  unfold a at hu
  linarith only [hu,hw,hq,hi,hr,S.margin_bound hh hg i,S.spectrum.le_height hh i]

end Sectors
end
end ZilberPink.Thermal
