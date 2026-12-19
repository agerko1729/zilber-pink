import ZilberPink.ACHSign
import ZilberPink.ACHColumns
import ZilberPink.ACHProjective

/-!
# Local weights on the determinant lines of a multivalued period map

The branch used pointwise and a holomorphic local determination
give the same untwisted frame and determinant lengths.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker Filter PuncturedLine WeightedDisk
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H U T F : ℂ → Mat r} {x : ℂ} {e : Rows r k}

def HasBranch (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H U : ℂ → Mat r) (x : ℂ) : Prop :=
  ∃ K T : ℂ → Mat r, AnalyticAt ℂ T x ∧ ∀ᶠ t in 𝓝 x,
    HorizontalAt w a Q K t ∧ U t * H t = T t * K t ∧
      ∀ (k : ℕ) (e : Rows r k), value w Q (level a e) (wedge e (H t)) = value w Q (level a e) (wedge e (K t))

theorem analytic_matrix_mul (hT : AnalyticAt ℂ T x) (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun t => T t * F t) x := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hT i) l).fun_mul
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF l) j)

theorem analytic_wedge (e : Rows r k) (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun t => wedge e (F t)) x := by
  exact (analytic_act hF (wedge e 1)).congr (Eventually.of_forall fun t => (wedge_eq e (F t)).symm)

theorem HasBranch.weights (h : HasBranch w a Q H U x) (he : Select a p e) :
    ∃ (g : ℂ → Rows r k → ℂ) (D : ℂ → ℝ), AnalyticAt ℂ g x ∧ ContinuousAt D x ∧ 0 < D x ∧
      IsLocalMax D x ∧ ∀ᶠ t in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧
        wedge e (U t * H t) = c • g t ∧ value w Q (level a e) (wedge e (H t)) = ‖c‖^2 * D t := by
  obtain ⟨K,T,hT,ht⟩ := h
  obtain ⟨F,hF,hF₀,hF',hmax⟩ := exists_weight_frame (ht.mono fun _ h => h.1)
  let g := fun t => wedge e (T t * F t)
  let D := fun t => value w Q (level a e) (wedge e (F t))
  refine ⟨g,D,analytic_wedge _ (analytic_matrix_mul hT hF),
    (continuous_value ..).continuousAt.comp (analytic_wedge _ hF).continuousAt,?_,?_,?_⟩
  · simpa only [D,hF₀] using he.wedge_pos ht.self_of_nhds.1.1
  · have hh := hmax k (level a e) (wedge e 1) (wedge_level a e)
    simpa only [← wedge_eq] using hh
  filter_upwards [hF',ht] with t hf ht
  obtain ⟨c,hc,heq⟩ := he.proportional hf.1 ht.1.1.basis (hf.2 p).ge
  refine ⟨c,hc,?_,?_⟩
  · simp only [g,ht.2.1,wedge_mul,heq,mulVec_smul]
  rw [ht.2.2 k e,heq,value_smul]

def test (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H U : ℂ → Mat r) (e s l : Rows r k) (b : ℂ) (t : ℂ) : ℝ :=
  ‖wedge e (U t * H t) s - b * wedge e (U t * H t) l‖^2 / value w Q (level a e) (wedge e (H t))

theorem HasBranch.analytic_ratio (h : HasBranch w a Q H U x) (he : Select a p e)
    (s l : Rows r k) (hl : wedge e (U x * H x) l ≠ 0) :
    AnalyticAt ℂ (fun t => wedge e (U t * H t) s / wedge e (U t * H t) l) x := by
  obtain ⟨g,_,hg,_,_,_,hv⟩ := h.weights he
  have hn : g x l ≠ 0 := by
    obtain ⟨c,_,hc,_⟩ := hv.self_of_nhds
    intro hz
    apply hl
    simp [hc,hz]
  refine ((analyticAt_pi_iff.mp hg s).div (analyticAt_pi_iff.mp hg l) hn).congr ?_
  filter_upwards [hv] with t ht
  obtain ⟨c,hc,hg,_⟩ := ht
  simp only [hg,Pi.div_apply,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

theorem HasBranch.test (h : HasBranch w a Q H U x) (he : Select a p e)
    (s l : Rows r k) (b : ℂ) : Test (test w a Q H U e s l b) x := by
  obtain ⟨g,D,hg,hd,hp,hm,hv⟩ := h.weights he
  have hf : AnalyticAt ℂ (fun t => g t s - b * g t l) x :=
    (analyticAt_pi_iff.mp hg s).sub (analyticAt_const.fun_mul (analyticAt_pi_iff.mp hg l))
  refine Test.of_weight hf hd hp hm ?_
  filter_upwards [hv] with t ht
  obtain ⟨c,hc,hg,hD⟩ := ht
  unfold HodgeMinors.test
  rw [hg,hD]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm b,← mul_sub,norm_mul,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

theorem Select.wedge_extension (he : Select a p e)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasBranch w a Q H U t ∧ Polarized w a Q (H t) ∧ (U t).det ≠ 0)
    (hb : ∀ s l b, Tendsto (fun t => test w a Q H U e s l b t * ‖t‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ g : ℂ → Rows r k → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g t = c • wedge e (U t * H t) := by
  refine projective_extension_of_tests (v := fun t => wedge e (U t * H t)) ?_ ?_ fun s l b => ?_
  · filter_upwards [h] with t ht
    apply he.wedge_ne
    rw [det_mul]
    exact mul_ne_zero ht.2.2 ht.2.1.basis
  · exact h.mono fun _ ht => ht.1.analytic_ratio he
  refine ⟨_,?_,hb s l b⟩
  filter_upwards [h] with t ht
  refine ⟨ht.1.test he s l b,?_⟩
  simp [test,(he.wedge_pos ht.2.1).ne',sub_eq_zero]

end
end ZilberPink.Coordinates.HodgeMinors
