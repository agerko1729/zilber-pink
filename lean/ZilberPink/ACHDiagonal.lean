import ZilberPink.ACBDisk
import ZilberPink.ABMMetric
import ZilberPink.ABMScalar

/-!
# Polynomial growth along a horizontal upper half-plane

Only a single marking on the half-plane is needed.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Set Filter FixedPart
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} (h : ∀ z : ℂ, 0 < z.im → HorizontalAt w a Q H z)

include h

private theorem halfplane_total {D : Pencil w a} (hD : D.Good) {v : Vec r} (hv : star v = v) (hn : v ≠ 0) :
    ∃ C N : ℕ, ∀ z : ℂ, 1 ≤ z.im → D.total Q (H z) v ≤ C * (1+‖z‖)^N := by
  let u := fun z => D.potential Q (H z) v
  have hh (z : ℂ) (hz : 0 < z.im) : ContinuousAt u z ∧ MaximumGerm u z ∧ u z < 0 :=
    disk_potential ((Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono h) hD hv hn
  have hu : anchorBall.Nonempty := ⟨_,Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨x,hx,hx'⟩ := anchorBall_compact.exists_isMaxOn hu
    (fun z hz => (hh z (anchorBall_upper hz)).1.continuousWithinAt)
  obtain ⟨C,N,hb⟩ := HalfplaneProduct.power_bound D.e_pos (neg_pos.mpr (hh x (anchorBall_upper hx)).2.2) 1
  refine ⟨C,N,fun z hz => ?_⟩
  obtain ⟨y,hy,hy'⟩ := bound_at_height (fun z hz => (hh z hz).1) (fun z hz => (hh z hz).2.2)
    (fun z hz => (hh z hz).2.1) z hz
  apply hb _ _ (le_add_of_nonneg_right (norm_nonneg _)) (hD _ _ (h z (zero_lt_one.trans_le hz)).1 v hv hn).1
  rw [pow_one]
  exact (neg_le_neg (hx' hy)).trans hy'

theorem halfplane_diagonal : ∃ C N : ℕ, ∀ z : ℂ, 1 ≤ z.im →
    ∀ i, (weilForm w a Q (H z) i i).re ≤ (C:ℝ) * (1+‖z‖)^N := by
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,he,hD⟩ := J.exists_good_pencil
  have hv (i : Fin r) : star (Pi.single i 1 : Vec r) = Pi.single i 1 := by simp
  have hn (i : Fin r) : (Pi.single i 1 : Vec r) ≠ 0 := by intro hh; simpa using congrFun hh i
  choose C N hb using fun i => halfplane_total h hD (hv i) (hn i)
  refine ⟨Finset.univ.sup C,Finset.univ.sup N,fun z hz i => ?_⟩
  rw [← J.total_single he (h z (zero_lt_one.trans_le hz)).1]
  refine (hb i z hz).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _))
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.le_sup (Finset.mem_univ _))

end ZilberPink.Coordinates.PuncturedLine
