import ZilberPink.Spectrum.Crossing.States

/-!
# Quadratic cutoffs for the two crossing sizes

The energy cutoffs and the shift use the same scale, fixed by the
state-count asymptotic. Polynomial factors from the flags and
differences do not contribute to the limiting logarithms.
-/

noncomputable section
namespace ZilberPink.Spectrum.Fermion
open Filter

def crossSize (E H : ℕ) (s : ℤ) := (H+1)^2 * H * count ((E:ℤ)+H+2*s).toNat

private def rounded (r : ℝ) (n : ℕ) : ℤ := ⌊r*(n:ℝ)^2⌋ + 1

private theorem rounded_pos {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 < (rounded r n).toNat := by
  have h := Int.floor_nonneg.mpr (mul_nonneg hr (sq_nonneg (n:ℝ)))
  unfold rounded
  omega

private theorem inv_square : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (nhds 0) := by
  simpa [div_pow] using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2

private theorem rounded_limit (r : ℝ) :
    Tendsto (fun n : ℕ => (rounded r n:ℝ)/(n:ℝ)^2) atTop (nhds r) := by
  have h := inv_square.const_add r
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2), rounded, Int.cast_add, Int.cast_one]
    exact (Int.lt_floor_add_one _).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ)^2 := by positivity
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', rounded, Int.cast_add, Int.cast_one]
  exact add_le_add_left (Int.floor_le _) 1

private theorem clamp_limit {v : ℕ → ℤ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => (v n:ℝ)/(n:ℝ)^2) atTop (nhds r)) :
    Tendsto (fun n : ℕ => ((v n).toNat:ℝ)/(n:ℝ)^2) atTop (nhds r) := by
  refine h.congr' ?_
  filter_upwards [(tendsto_order.mp h).1 0 hr] with n hn
  have hv : 0 ≤ v n := by
    by_contra! hneg
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hneg.le) (sq_nonneg _))
  rw [← Int.cast_natCast (v n).toNat, Int.toNat_of_nonneg hv]

private theorem log_quadratic {H : ℕ → ℕ} {r : ℝ} (hp : ∀ n, 0 < H n) (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => (H n:ℝ)/(n:ℝ)^2) atTop (nhds r)) :
    Tendsto (fun n : ℕ => Real.log (H n:ℝ)/n) atTop (nhds 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)/n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu := ((h.log hr.ne').mul (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).add (hl.const_mul 2)
  simp only [mul_zero, add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hH : (H n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hp n)).ne'
  rw [Real.log_div hH (by positivity), Real.log_pow]
  ring

private theorem flags_limit {H : ℕ → ℕ} {r : ℝ} (hp : ∀ n, 0 < H n) (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => (H n:ℝ)/(n:ℝ)^2) atTop (nhds r)) :
    Tendsto (fun n : ℕ => Real.log (((H n+1)^2 * H n : ℕ):ℝ)/n) atTop (nhds 0) := by
  have h₁ : Tendsto (fun n : ℕ => ((H n+1:ℕ):ℝ)/(n:ℝ)^2) atTop (nhds r) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using h.add inv_square
  have hh := log_quadratic (H := fun n => H n + 1) (fun _ => Nat.succ_pos _) hr h₁
  have hl := (hh.const_mul 2).add (log_quadratic hp hr h)
  simp only [mul_zero, add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hH : 0 < H n := hp n
  dsimp only
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

theorem crossing_growth {t u δ : ℝ} (ht : 0 < t) (hu : 0 < u) (hδ : |δ| < t^2+u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ), (∀ n, 0 < H n) ∧
      Tendsto (fun n : ℕ => Real.log ((count (H n)-1:ℕ):ℝ) / n) atTop (nhds t) ∧
      Tendsto (fun n : ℕ => Real.log (count (E n):ℝ) / n) atTop (nhds u) ∧
      Tendsto (fun n : ℕ => Real.log (crossSize (E n) (H n) (s n):ℝ) / n)
        atTop (nhds (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.log (crossSize (E n) (H n) (-s n):ℝ) / n)
        atTop (nhds (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨c, hc, hscale⟩ := count_scaled
  have hsqrt (r : ℝ) (hr : 0 < r) : c * Real.sqrt (r/c^2) = Real.sqrt r := by
    rw [Real.sqrt_div hr.le, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne']
  let H := fun n => (rounded (t^2/c^2) n).toNat
  let E := fun n => (rounded (u^2/c^2) n).toNat
  let s := rounded (δ/(2*c^2))
  have hH : ∀ n, 0 < H n := rounded_pos (by positivity)
  have hlH : Tendsto (fun n : ℕ => (H n:ℝ)/(n:ℝ)^2) atTop (nhds (t^2/c^2)) :=
    clamp_limit (by positivity) (rounded_limit _)
  have hlE : Tendsto (fun n : ℕ => (E n:ℝ)/(n:ℝ)^2) atTop (nhds (u^2/c^2)) :=
    clamp_limit (by positivity) (rounded_limit _)
  have hflags := flags_limit hH (by positivity) hlH
  have hcross (d : ℝ) (v : ℕ → ℤ) (hd : 0 < t^2+u^2+d)
      (hv : Tendsto (fun n : ℕ => (v n:ℝ)/(n:ℝ)^2) atTop (nhds (d/(2*c^2)))) :
      Tendsto (fun n : ℕ => Real.log (crossSize (E n) (H n) (v n):ℝ) / n)
        atTop (nhds (Real.sqrt (t^2+u^2+d))) := by
    let X := fun n => (E n:ℤ)+H n+2*v n
    have hr : 0 < (t^2+u^2+d)/c^2 := div_pos hd (sq_pos_of_pos hc)
    have hx : Tendsto (fun n : ℕ => (X n:ℝ)/(n:ℝ)^2) atTop (nhds ((t^2+u^2+d)/c^2)) := by
      have he : u^2/c^2 + t^2/c^2 + 2*(d/(2*c^2)) = (t^2+u^2+d)/c^2 := by ring
      rw [← he]
      simpa only [X, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, add_div,
        mul_div_assoc] using (hlE.add hlH).add (hv.const_mul 2)
    have hcnt := (hscale _ _ hr (clamp_limit hr hx)).1
    rw [hsqrt _ hd] at hcnt
    have hl := hflags.add hcnt
    rw [zero_add] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    have hp : 0 < H n := hH n
    have hq : 0 < count (X n).toNat := count_pos _
    change _ = Real.log ((((H n+1)^2 * H n * count (X n).toNat):ℕ):ℝ) / n
    rw [Nat.cast_mul ((H n+1)^2 * H n), Real.log_mul (by positivity) (by positivity), add_div]
  refine ⟨H, E, s, hH, ?_, ?_, ?_, ?_⟩
  · simpa only [hsqrt _ (sq_pos_of_pos ht), Real.sqrt_sq ht.le] using
      (hscale H _ (by positivity) hlH).2
  · simpa only [hsqrt _ (sq_pos_of_pos hu), Real.sqrt_sq hu.le] using
      (hscale E _ (by positivity) hlE).1
  · exact hcross δ s (by linarith [(abs_lt.mp hδ).1]) (rounded_limit _)
  rw [sub_eq_add_neg]
  refine hcross (-δ) (fun n => -s n) (by linarith [(abs_lt.mp hδ).2]) ?_
  simpa only [Int.cast_neg, neg_div, s] using (rounded_limit (δ/(2*c^2))).neg

end ZilberPink.Spectrum.Fermion
