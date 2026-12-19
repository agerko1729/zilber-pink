import ZilberPink.ACIDisk
import ZilberPink.ZXPencil

/-!
# A disk radius depending only on rank

Use the rank-uniform pencil in the doubling argument of ACIDisk.
Its quadratic form on real vectors is exactly the Weil form.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {R δ : ℝ}

open FixedPart PuncturedLine

private theorem balanced_inverse {x : ℂ} (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q H z)
    (J : Layers w a) {e : ℝ} (he : 0 < e) (hD : (J.balancedPencil e he).Good)
    (v : Vec r) (hv : star v = v) (hn : v ≠ 0) {b : ℝ} (hb : 0 < b) :
    let u := fun z => -((sq w a Q (H z) v / b)^(-e))
    ContinuousAt u x ∧ MaximumGerm u x := by
  obtain ⟨hc,hm,_⟩ := disk_potential h hD hv hn
  have hp : 0 < (b^(-e))⁻¹ := by positivity
  have hh : (fun z => (b^(-e))⁻¹ * (J.balancedPencil e he).potential Q (H z) v) =ᶠ[𝓝 x]
      fun z => -((sq w a Q (H z) v / b)^(-e)) := by
    filter_upwards [h] with z hz
    rw [Real.div_rpow (sq_nonneg hz.1 v) hb.le,div_eq_inv_mul,Pencil.potential,J.balanced_total_eq he hz.1 hv,
    ← J.total_eq he hz.1 hv,J.total_weil he hz.1 hv,boundedPower,mul_neg]
    rfl
  exact ⟨(continuousAt_const.mul hc).congr_of_eventuallyEq hh.symm,(hm.const_mul hp).congr hh⟩

private theorem uniform_doubling (r : ℕ) :
    ∃ L : ℝ, 2 < L ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) (s : ℝ), 0 < s →
      (∀ z, ‖z‖ ≤ L*s → ∀ᶠ t in 𝓝 z, HorizontalAt w a Q H t) →
      Controlled w a Q H s → Controlled w a Q H (2*s) := by
  obtain ⟨e,he,hbal⟩ := Layers.uniform_balanced r
  have he' := neg_neg_of_pos he
  have hlt : (5/4:ℝ)^(-e) < (6/5:ℝ)^(-e) := Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) he'
  obtain ⟨L,hL,h⟩ := exists_doubling_ratio innerRatio_pos innerRatio_lt hlt
  refine ⟨L,hL,fun w a Q H s hs ha hb z hz v hv => ?_⟩
  obtain ⟨J,hJ⟩ := exists_small_layers w a
  have hD := J.good_balanced he (hbal w a J hJ)
  by_cases hn : v = 0
  · simp [hn,sq,MetricCompact.quadratic]
  have hsL : s ≤ L*s := le_mul_of_one_le_left hs.le (by linarith only [hL])
  let b := sq w a Q (H 0) v
  have hp : 0 < b := sq_pos (ha 0 (by simpa using hs.le.trans hsL)).self_of_nhds.1 hn
  let u := fun t => sq w a Q (H t) v / b
  have hu : ∀ t, ‖t‖ ≤ L*s → 0 < u t := fun t ht => div_pos (sq_pos (ha t ht).self_of_nhds.1 hn) hp
  have hbound : -(u z ^ (-e)) ≤ -((5/4:ℝ)^(-e)) := by
    refine h s hs (fun t => -(u t ^ (-e))) ?_ ?_ z hz
    · intro t ht
      obtain ⟨hc,hm⟩ := balanced_inverse (ha _ ht) J he hD v hv hn hp
      exact ⟨hc,hm,neg_nonpos.mpr (Real.rpow_nonneg (hu _ ht).le _)⟩
    intro t ht
    have hh : u t ≤ 6/5 := hb.inner hs (fun y hy => ha y (hy.trans hsL)) v hv hn ht
    have ht' := ht.trans ((mul_lt_of_lt_one_left hs innerRatio_lt).le.trans hsL)
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos (hu t ht') hh he'.le)
  apply (div_le_iff₀ hp).mp
  by_contra! hh
  exact (Real.rpow_lt_rpow_of_neg (by norm_num) hh he').not_ge (neg_le_neg_iff.mp hbound)

theorem exists_rank_disk_bound (r : ℕ) :
    ∃ L : ℝ, 2 < L ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) (s : ℝ), 0 < s →
      (∀ z, ‖z‖ ≤ L*s → ∀ᶠ t in 𝓝 z, HorizontalAt w a Q H t) → Controlled w a Q H s := by
  obtain ⟨L,hL,h⟩ := uniform_doubling r
  have hpos : 0 < L := by linarith only [hL]
  refine ⟨L,hL,fun w a Q H s hs ha => ?_⟩
  have h₀ := initial_bound (ha 0 (by simpa using (mul_pos hpos hs).le))
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp h₀
  have hi (n : ℕ) (t : ℝ) (ht : 0 < t) (hts : t ≤ s) (hnt : t < n*d) : Controlled w a Q H t := by
    induction n generalizing t with
    | zero => simp only [Nat.cast_zero,zero_mul] at hnt; exact (ht.not_gt hnt).elim
    | succ n ih =>
      by_cases hn : n = 0
      · have he : t < d := by simpa [hn] using hnt
        exact fun z hz v _ => hu (by simpa using hz.trans_lt he) v
      have he : t/2 < n*d := by
        have hh : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [Nat.cast_succ,add_mul,one_mul] at hnt
        linarith only [hnt,le_mul_of_one_le_left hd.le hh]
      have hh : t/2 ≤ s := (half_le_self ht.le).trans hts
      have hh' := h w a Q H (t/2) (half_pos ht) (fun z hz =>
        ha z (hz.trans (mul_le_mul_of_nonneg_left hh hpos.le))) (ih _ (half_pos ht) hh he)
      rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh'
  obtain ⟨n,hn⟩ := exists_nat_gt (s/d)
  exact hi n s hs le_rfl ((div_lt_iff₀ hd).mp hn)

end ZilberPink.Coordinates.DiskMetric
