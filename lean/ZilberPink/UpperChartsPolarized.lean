import ZilberPink.UpperChartsFrame

/-!
# The integral alternating polarization in upper half-plane coordinates
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

theorem alternating (v u : Vec 2) : pairing form v u = v 1 * u 0 - v 0 * u 1 := by
  simp [pairing,form,Fin.sum_univ_two,sub_eq_add_neg,add_comm]

private theorem last_ne_zero {v : Vec 2} {τ : ℂ} (hv : v 0 = τ*v 1) (hn : v ≠ 0) : v 1 ≠ 0 := by
  intro h
  apply hn
  funext i
  fin_cases i <;> simp [hv,h]

private theorem pairing_star {v : Vec 2} {τ : ℂ} (hv : v 0 = τ*v 1) :
    pairing form v (star v) = (star τ - τ) * (Complex.normSq (v 1) : ℂ) := by
  rw [alternating,← Complex.mul_conj]
  simp only [Pi.star_apply,hv,star_mul,Complex.star_def]
  ring

theorem polarized {τ : ℂ} (hτ : 0 < τ.im) : Polarized 1 label form (splitting τ) := by
  unfold splitting
  refine ⟨?_,by norm_num [form,Matrix.det_fin_two],?_,?_,?_,?_⟩
  · rw [det_frame,sub_ne_zero]
    intro he
    have ht := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at ht
    linarith only [ht,hτ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [form]
  · intro p v hv
    rcases piece_cases hv with rfl | rfl | rfl
    · apply (second _ _ _).mpr
      simp [Pi.star_apply,(first _ _ _).mp hv]
    · apply (first _ _ _).mpr
      simp [Pi.star_apply,(second _ _ _).mp hv]
    · rw [star_zero]
      exact zero_in_columnSpace _ _
  · intro p q v u hv hu hn
    rw [alternating]
    rcases piece_cases hv with rfl | rfl | rfl
    · rcases piece_cases hu with rfl | rfl | rfl
      · rw [(first _ _ _).mp hv,(first _ _ _).mp hu]
        ring
      · exact (hn rfl).elim
      · simp
    · rcases piece_cases hu with rfl | rfl | rfl
      · exact (hn rfl).elim
      · rw [(second _ _ _).mp hv,(second _ _ _).mp hu]
        ring
      · simp
    · simp
  · intro p v hv hn
    rcases piece_cases hv with rfl | rfl | hz
    · have h := (first _ _ _).mp hv
      rw [pairing_star h]
      have hpos := Complex.normSq_pos.mpr (last_ne_zero h hn)
      norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im]
      nlinarith only [mul_pos hτ hpos]
    · have h := (second _ _ _).mp hv
      rw [pairing_star h]
      have hpos := Complex.normSq_pos.mpr (last_ne_zero h hn)
      norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im]
      nlinarith only [mul_pos hτ hpos]
    · exact (hn hz).elim

end UpperCharts

end
end ZilberPink.Coordinates
