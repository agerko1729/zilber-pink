import ZilberPink.FaceGrowthUpper

/-!
# Two-sided comparison at the largest height

The polarization and Weil operator give the reverse inequality
without any change in the comparison constant.
-/

namespace ZilberPink.Coordinates

open Matrix Filter NormedSpace Set WeightEstimate DiskMetric

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem DiskMetric.comparison_symm {B C : Mat r} (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    {L : ℝ} (h : ∀ v : Vec r, star v = v → sq w a Q C v ≤ L * sq w a Q B v) (v : Vec r) (hv : star v = v) :
    sq w a Q B v ≤ L * sq w a Q C v := by
  by_cases he : v = 0
  · simp [he,DiskMetric.sq,MetricCompact.quadratic]
  have hp := sq_pos hB he
  have hh := h _ (dual_real hB hv)
  rw [sq_dual hB hv] at hh
  have hg : sq w a Q B v ≤ ‖pairing Q (dual w a B v) v‖ := by
    rw [sq_eq,hv]
    exact Complex.re_le_norm _
  have hb := (pow_le_pow_left₀ hp.le hg 2).trans ((pairing_bound hC _ hv).trans
    (mul_le_mul_of_nonneg_right hh (DiskMetric.sq_nonneg hC v)))
  exact le_of_mul_le_mul_left (by nlinarith only [hb]) hp

namespace JointCusp.Pencils

variable {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {D : Chains (generator N (index 1))}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hc : CommonWeights N D)

include h hn hc

theorem common_norm (R : ℝ) :
    ∃ b C : ℝ, 1 < b ∧ 0 < C ∧ ∀ t z y, Box z b t R → ‖y‖ ≤ 1/2 → ∀ v, star v = v →
      D.normSq t v ≤ C * sq w a Q (H (z,y)) v ∧ sq w a Q (H (z,y)) v ≤ C * D.normSq t v := by
  obtain ⟨b,C,hb,hC,hc'⟩ := h.common_upper hn hc R
  obtain ⟨P,hP,hp⟩ := h.sector_norm hn (fun _ => zero_lt_one) D 1
  obtain ⟨B,hB⟩ := eventually_atTop.mp hp
  let L := P*(C*P)
  refine ⟨max b B,max L C,hb.trans_le (le_max_left ..),hC.trans_le (le_max_right ..),?_⟩
  intro t z y hz hy v hv
  have hz' := hz.enlarge (le_max_left ..) le_rfl
  have ht := (zero_lt_one.trans hb).trans_le hz'.height
  have hx : (z,y) ∈ region k d := ⟨fun i => (zero_lt_one.trans hb).trans_le (hz'.low i),
    mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))⟩
  have hp' := (h.marked _ hx).1
  let u := (((t:ℂ)*Complex.I) • index (1 : Fin k → ℕ),(0:Vec d))
  have hu : u ∈ sector k d 1 t := ray_sector (fun _ => zero_lt_one) (fun _ => by simp) ht.le
  have hq := (h.marked u (sector_mem ht hu)).1
  have ha := hB t ((le_max_right ..).trans hz.height) _ hu
  have hh := hc' t z y hz' hy
  have he (v : Vec r) (hv : star v = v) : sq w a Q (H (z,y)) v ≤ (C*P)*sq w a Q (H u) v := by
    rw [mul_assoc]
    exact (hh v hv).trans (mul_le_mul_of_nonneg_left (ha _ hv).1 hC.le)
  have hi := DiskMetric.comparison_symm hq hp' he v hv
  have hl : D.normSq t v ≤ L * sq w a Q (H (z,y)) v := by
    rw [show L = _ from rfl,mul_assoc]
    exact (ha v hv).1.trans (mul_le_mul_of_nonneg_left hi hP.le)
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (DiskMetric.sq_nonneg hp' _)),
    (hh _ hv).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (D.normSq_nonneg ht.le _))⟩

end JointCusp.Pencils
end ZilberPink.Coordinates
