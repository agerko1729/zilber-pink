import ZilberPink.UniformClassStrip

/-! # A finite set of classes and positive combinations of logarithms at a crossing -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace Filter WeightDescent HodgeMinors Set
open scoped Topology
variable {r k d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

theorem down_small {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ z : Vec k, (∀ i, B ≤ (z i).im) → ‖down z‖ < ε := by
  let B := max 0 (1 - Real.log ε)
  have hb : 0 ≤ B := le_max_left ..
  have ht : -B < Real.log ε := by unfold B; linarith only [le_max_right 0 (1 - Real.log ε)]
  refine ⟨B,fun z hz => lt_of_le_of_lt ?_ (show Real.exp (-B) < ε from (Real.exp_lt_exp.mpr ht).trans_eq (Real.exp_log hε))⟩
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
  rw [down,Complex.norm_exp,Real.exp_le_exp]
  simp [turn,Complex.mul_re,Complex.mul_im]
  nlinarith only [hz j,hb,Real.two_le_pi]

theorem Pencils.finite_corner (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    (hF : Unwinds a H N F) (hw : w = 2*p) (hk : 0 < k) (R K : ℝ) :
    ∃ (B ε C : ℝ) (S : Finset (Vec r)), 0 < ε ∧ ∀ (z : Vec k) (y : Vec d),
      (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) → ‖y‖ < ε → ∀ v, Integral v →
        v ∈ step a (H (z,y)) p → (pairing Q v v).re ≤ K →
        v ∈ S ∧ (∃ c : Vec k, ‖c‖ ≤ C ∧ (generator N (z-c)).mulVec v = 0) ∧
        ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ (generator N (index m)).mulVec v = 0 := by
  obtain ⟨B,C,S,hh⟩ := h.finite_strip hn hF hw hk (abs_nonneg R) K
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨D,hD⟩ := down_small (k := k) hε
  refine ⟨max (C+1) (max B D),ε,C,S,hε,fun z y hz hr hy v hv hs hK => ?_⟩
  have hz' (i) := (le_max_right (C+1) (max B D)).trans (hz i)
  have had : (down z,y) ∈ Metric.ball 0 ε :=
    mem_ball_zero_iff.mpr (max_lt (hD z (fun i => (le_max_right ..).trans (hz' i))) hy)
  obtain ⟨hu,c,hc,he⟩ := he had z rfl (fun i => (le_max_left ..).trans (hz' i))
    (fun i => (hr i).trans (le_abs_self R)) v hv hs hK
  refine ⟨hu,⟨c,hc,he⟩,?_⟩
  have ht (j : Fin k) : 0 < ((z-c) j).im := by
    rw [Pi.sub_apply,Complex.sub_im,sub_pos]
    exact ((Complex.im_le_norm _).trans ((norm_le_pi_norm c j).trans hc)).trans_lt
      ((lt_add_one C).trans_le ((le_max_left ..).trans (hz j)))
  exact exists_positive_index (hn.rational_kernel hv) he ht

end ZilberPink.Coordinates.JointCusp
