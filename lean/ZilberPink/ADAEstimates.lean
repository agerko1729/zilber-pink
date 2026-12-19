import ZilberPink.ADACutoff

/-! # Integral classes of bounded pairing on a strip -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix DiskMetric NormedSpace WeightDescent FiniteMonodromy

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}
  {N B : Mat r}

theorem sq_middle (h : Polarized w a Q B) (hw : w = 2*p) {v : Vec r}
    (hv : star v = v) (hm : v ∈ step a B p) : sq w a Q B v = (pairing Q v v).re := by
  have he := (h.piece_iff_steps p v).mpr ⟨hm,by rw [hv,show w-p = p by omega]; exact hm⟩
  rw [sq_piece h he,energy,hv,hw,sub_self,_root_.zpow_zero,one_mul]

theorem Chains.estimates (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (K : ℝ) (c : ℂ) :
    ∃ (b C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ z : ℂ, b < z.im → ∀ v, Integral v → D.normSq z.im v ≤ K →
      v ∈ D.level 0 ∧ ‖(c • D.cutoff (-1)).mulVec v‖ ≤ C ∧ ‖v‖ ≤ C * (1+‖z‖)^m := by
  obtain ⟨m,hm⟩ := D.bottom_bound
  obtain ⟨b,hb⟩ := D.integral_below hr K
  let R := (|K| + 1) * D.totalLength
  have hp : 0 ≤ R := mul_nonneg (by positivity) D.length_nonneg
  refine ⟨max 1 b,max (‖c‖ * R) R,m,hp.trans (le_max_right ..),fun z hz v hv h => ?_⟩
  obtain ⟨hy,hz⟩ := max_lt_iff.mp hz
  refine ⟨(D.mem_level _ _).mpr (hb z.im hz v hv h),?_,?_⟩
  · let u := (D.cutoff (-1)).mulVec v
    have hu := (D.cutoff_bound hy.le 0 v).trans (h.trans (le_abs_self K))
    rw [_root_.zpow_zero,one_mul,zero_sub] at hu
    have hh : ‖u‖ ≤ R := (D.norm_bound u).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hu]) D.length_nonneg)
    rw [smul_mulVec,norm_smul]
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (le_max_left ..)
  have hpos : 0 ≤ z.im := zero_le_one.trans hy.le
  have ht := (hm z.im hy.le v).trans (mul_le_mul_of_nonneg_left (h.trans (le_abs_self K)) (pow_nonneg hpos m))
  have hm' := one_le_pow₀ (n := m) hy.le
  calc
    ‖v‖ ≤ (D.normSq 1 v + 1) * D.totalLength := D.norm_bound v
    _ ≤ (z.im^m * (|K|+1)) * D.totalLength := by
      rw [mul_add,mul_one]
      exact mul_le_mul_of_nonneg_right (add_le_add ht hm') D.length_nonneg
    _ = R * z.im^m := by unfold R; ring
    _ ≤ _ := mul_le_mul (le_max_right ..) (pow_le_pow_left₀ hpos
        ((Complex.im_le_norm z).trans (le_add_of_nonneg_left zero_le_one)) m)
      (pow_nonneg hpos m) (hp.trans (le_max_right ..))

theorem Shift.class_estimates (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (D : Chains N) (K R : ℝ) (c : ℂ) :
    ∃ (b C : ℝ) (m : ℕ), ∀ z : ℂ, b < z.im → |z.re| ≤ R →
      ∀ v, Integral v → v ∈ step a (H z) p → (pairing Q v v).re ≤ K →
        v ∈ D.level 0 ∧ ‖(c • D.cutoff (-1)).mulVec v‖ ≤ C ∧ ‖v‖ ≤ C * (1+‖z‖)^m := by
  obtain ⟨b,A,hA,ha⟩ := h.norm_comparison hn (hr (starRingAut (R := ℂ))) D R
  obtain ⟨b',C,m,_,hb⟩ := D.estimates hr (A*K) c
  refine ⟨max 0 (max b b'),C,m,fun z hz hR v hv hs hq => ?_⟩
  obtain ⟨hz,hz'⟩ := max_lt_iff.mp hz
  obtain ⟨hz',hz''⟩ := max_lt_iff.mp hz'
  refine hb _ hz'' _ hv ((ha _ hz' hR v).1.trans ?_)
  rw [sq_middle (h.horizontal _ hz).1 hw hv.real hs]
  exact mul_le_mul_of_nonneg_left hq hA.le

end ZilberPink.Coordinates.WeightEstimate
