import ZilberPink.Spectrum.Presentations.Component
import ZilberPink.YYMesh

/-!
# The laws of a finite mesh

The squared displacement from the first endpoint uses the
mesh height. The displacement from the other uses the
height minus the relative position. See Appendix A.3 of
the manuscript and §B3 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Transport
open MeasureTheory
noncomputable section

namespace Law
variable (P : Law) (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ |x|)

include hf hb in
theorem integrable_transformed : Integrable (fun x => f x ^ 2) P.μ := by
  refine P.sq_integrable.mono' (hf.pow 2).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_pow,← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _

def transformed : Law where
  μ := P.μ.map f
  prob := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  sq_integrable := (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
    hf.measurable.aemeasurable).mpr (P.integrable_transformed f hf hb)

theorem transformed_test (s : ℝ) :
    (P.transformed f hf hb).test false s = ∫ x, max (f x - s) 0 ∂P.μ :=
  integral_map hf.measurable.aemeasurable
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable

theorem transformed_second : (P.transformed f hf hb).second = ∫ x, f x^2 ∂P.μ :=
  integral_map hf.measurable.aemeasurable (continuous_id.pow 2).aestronglyMeasurable

def reflect := P.transformed (fun x => -x) continuous_neg (fun _ => (abs_neg _).le)

theorem reflect_test (s : ℝ) : P.reflect.test false s = P.test true s :=
  P.transformed_test _ _ _ s

end Law

namespace Mesh
variable (M : Mesh)

def mirror : Mesh := ⟨M.points.image Neg.neg,by exact Finset.mem_image.mpr ⟨0,M.zero_mem,neg_zero⟩⟩

theorem mirror_height (z : ℝ) : M.mirror.height (-z) = M.height z - z := by
  have he (v : ℝ) : min (-v) (-z - -v) = min v (z-v) - z := by
    rw [← min_sub_sub_right,min_comm]
    congr 1 <;> ring
  apply le_antisymm
  · apply Finset.sup'_le
    rintro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    rw [he]
    exact sub_le_sub_right (Finset.le_sup' (fun w => min w (z-w)) hv) _
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro v hv
  rw [← sub_le_iff_le_add,← he]
  exact Finset.le_sup' (fun w => min w (-z-w)) (Finset.mem_image_of_mem Neg.neg hv)

theorem abs_height (x : ℝ) : |M.height x| ≤ |x| := by
  rw [abs_le]
  obtain ⟨ha,hb⟩ := M.deficit x
  constructor <;> linarith only [ha,hb,le_abs_self x,neg_le_abs x]

theorem abs_height_sub (x : ℝ) : |M.height x - x| ≤ |x| := by
  rw [← M.mirror_height,← abs_neg x]
  exact M.mirror.abs_height _

def firstLaw (P : Law) := P.transformed M.height M.continuous_height M.abs_height

def lastLaw (P : Law) := P.transformed (fun x => M.height x - x)
  (M.continuous_height.sub continuous_id) M.abs_height_sub

theorem lastLaw_test (P : Law) (s : ℝ) :
    (M.lastLaw P).test false s = ∫ x, max (M.mirror.height x - s) 0 ∂P.reflect.μ := by
  rw [lastLaw,Law.transformed_test]
  change _ = ∫ x, max (M.mirror.height x - s) 0 ∂(P.μ.map Neg.neg)
  rw [integral_map continuous_neg.measurable.aemeasurable
    ((M.mirror.continuous_height.sub continuous_const).max continuous_const).aestronglyMeasurable]
  simp only [mirror_height]

theorem error_identity (P : Law) :
    4 * M.error P ^ 2 + P.second = 2 * ((M.firstLaw P).second + (M.lastLaw P).second) := by
  let f := fun x => M.height x ^ 2
  let g := fun x => (M.height x - x) ^ 2
  have hf : Integrable f P.μ := P.integrable_transformed _ M.continuous_height M.abs_height
  have hg : Integrable g P.μ :=
    P.integrable_transformed _ (M.continuous_height.sub continuous_id) M.abs_height_sub
  have he : 4 * (∫ x, (x/2-M.height x)^2 ∂P.μ) =
      2 * ((∫ x, f x ∂P.μ) + ∫ x, g x ∂P.μ) - P.second := by
    have h₂ : Integrable (fun x => 2*(f x + g x)) P.μ := (hf.add hg).const_mul 2
    rw [← integral_const_mul,← integral_add hf hg,← integral_const_mul,Law.second,
      ← integral_sub h₂ P.sq_integrable]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold f g
    ring
  unfold error
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),he,sub_add_cancel,
    firstLaw,lastLaw,Law.transformed_second,Law.transformed_second]

end Mesh
end
end ZilberPink.Transport
