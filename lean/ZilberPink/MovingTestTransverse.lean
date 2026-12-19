import ZilberPink.ACIDisk

/-! # Uniform comparison with a transverse pencil -/

namespace ZilberPink.Coordinates.DiskMetric

open Filter Set Metric PuncturedLine
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → ℂ → Mat r}

theorem transverse_bound {U : Set E} (hU : U ∈ 𝓝 (0:E))
    (hh : ∀ z : ℂ, 0 < z.im → ∀ (y : E) (c : ℂ), c • y ∈ U → HorizontalAt w a Q (fun t => H (t • y) z) c) :
    ∀ᶠ y in 𝓝 (0:E), ∀ z : ℂ, 0 < z.im → ∀ v : Vec r, star v = v →
      sq w a Q (H 0 z) v ≤ 2 * sq w a Q (H y z) v := by
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨L,hL,hb⟩ := exists_disk_bound w a
  have hl : 0 < L := by linarith only [hL]
  filter_upwards [ball_mem_nhds (0:E) (div_pos hR hl)] with y hy z hz v hv
  have hy' : ‖y‖ < R/L := by simpa using hy
  let K := fun t : ℂ => H (t • y) z
  have hk (c : ℂ) (hc : ‖c‖ ≤ L*1) : ∀ᶠ t in 𝓝 c, HorizontalAt w a Q K t := by
    have hn : ‖c • y‖ < R := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hc) (norm_nonneg _)).trans_lt
        (by simpa only [mul_comm] using (lt_div_iff₀ hl).mp hy')
    have ha : Continuous (fun t : ℂ => ‖t • y‖) := by fun_prop
    filter_upwards [(ha.tendsto c).eventually (gt_mem_nhds hn)] with t ht
    exact hh _ hz y t (hU (by simpa using ht))
  have h₀ := (hk 0 (by simpa using hl.le)).self_of_nhds.1
  have h₁ := (hk 1 (by rw [norm_one,mul_one];linarith only [hL])).self_of_nhds.1
  have h := reverse_bound h₀ h₁ (hb Q K 1 zero_lt_one hk 1 (by simp)) v hv
  have h' := sq_nonneg h₀ v
  simp only [K,one_smul,zero_smul] at h h'
  linarith only [h,h']

end ZilberPink.Coordinates.DiskMetric
