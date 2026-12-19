import ZilberPink.ACVGradedForm
import ZilberPink.ACBConjugator

/-!
# Uniform bounds on projections in the rescaled marking
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix Filter FixedPart FiniteMonodromy PuncturedLine DiskMetric NormedSpace Module
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}
    {N B : Mat r}

theorem sq_push (hB : Polarized w a Q B) (e : RationalChange r) (u : Vec r) :
    sq w a (e.pushPairing Q) (e.l * B) (e.l.mulVec u) = sq w a Q B u := by
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat i j
    simp [← hq]
  have ht := intertwine_torusOperator hB (e.polarized_pushPairing hB) hr
    (fun p => (columnSpace_mul ..).symm) Complex.I
  unfold DiskMetric.sq MetricCompact.quadratic weilForm
  simp only [← mulVec_mulVec,dotProduct_transpose_mulVec,← pairing_eq_dotProduct]
  rw [star_action hr,mulVec_mulVec,ht,← mulVec_mulVec,e.pushPairing_isometry]

theorem sq_piece (hB : Polarized w a Q B) {u : Vec r} {p : ℤ} (hu : u ∈ piece a B p) :
    sq w a Q B u = energy w p Q u := by
  unfold DiskMetric.sq MetricCompact.quadratic weilForm energy
  rw [← mulVec_mulVec,dotProduct_transpose_mulVec,weil_piece hB hu,smul_dotProduct,smul_eq_mul,pairing_eq_dotProduct]

theorem sq_parts (hB : Polarized w a Q B) (v : Vec r) (p : ℤ) :
    sq w a Q B ((parts a B p).mulVec v) ≤ sq w a Q B v := by
  rw [parts_apply,sq_piece hB (hodgeComponent_mem ..)]
  change mass w a Q B v p ≤ _
  by_cases hz : mass w a Q B v p = 0
  · rw [hz]; exact DiskMetric.sq_nonneg hB v
  obtain ⟨i,hi⟩ := label_of_mass hz
  unfold DiskMetric.sq MetricCompact.quadratic weilForm
  rw [weil_metric_formula hB,Complex.re_sum]
  exact Finset.single_le_sum (fun q _ => mass_nonneg hB v q) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)

namespace Chains

variable (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

def rescaled (H : ℂ → Mat r) (n : ℕ) := (D.change hr n).l * H (vertical n)

theorem rescaled_bounds (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let P := (D.change hr n).pushPairing Q
      let F := D.rescaled hr H n
      Polarized w a P F ∧ ∀ v, D.normSq 1 v ≤ C * sq w a P F v ∧ sq w a P F v ≤ C * D.normSq 1 v := by
  obtain ⟨b,C,hC,hb⟩ := h.norm_comparison hn (hr (starRingAut (R := ℂ))) D 0
  refine ⟨C,hC,?_⟩
  filter_upwards [height_large.eventually (eventually_gt_atTop (max 0 b))] with n hn
  have hp : 0 < (vertical n).im := by rw [vertical_im]; exact (le_max_left ..).trans_lt hn
  have hz : b < (vertical n).im := by rw [vertical_im]; exact (le_max_right ..).trans_lt hn
  let e := D.change hr n
  have hB := (h.horizontal _ hp).1
  refine ⟨e.polarized_pushPairing hB,fun v => ?_⟩
  have hh := hb _ hz (by simp) (e.v.mulVec v)
  rw [vertical_im,← D.change_normSq hr,← sq_push hB e,mulVec_mulVec,e.lv,one_mulVec] at hh
  exact hh

theorem continuous_normSq : Continuous (D.normSq 1) :=
  continuous_finsetSum _ fun s _ => continuous_const.mul ((D.B.coord s).continuous_of_finiteDimensional.norm.pow 2)

theorem norm_bound (v : Vec r) : ‖v‖ ≤ (D.normSq 1 v + 1) * ∑ s, ‖D.B s‖ := by
  classical
  have h (s : D.Index) : ‖D.B.coord s v‖^2 ≤ D.normSq 1 v := by
    simp only [normSq,_root_.one_zpow,one_mul]
    exact Finset.single_le_sum (fun t _ => _root_.sq_nonneg ‖D.B.coord t v‖) (Finset.mem_univ s)
  conv_lhs => rw [← D.B.sum_repr v]
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_smul,← Basis.coord_apply]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith only [h s,_root_.sq_nonneg (‖D.B.coord s v‖ - 1/2)]

theorem normSq_pos {v : Vec r} (hv : v ≠ 0) : 0 < D.normSq 1 v := by
  obtain ⟨s,hs⟩ : ∃ s, D.B.repr v s ≠ 0 := by
    by_contra! h
    apply hv
    rw [← D.B.sum_repr v]
    simp only [h,zero_smul,Finset.sum_const_zero]
  simp only [normSq,_root_.one_zpow,one_mul,Basis.coord_apply]
  exact Finset.sum_pos' (fun _ _ => _root_.sq_nonneg _) ⟨s,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hs) _⟩

end Chains
end
end ZilberPink.Coordinates.WeightEstimate
