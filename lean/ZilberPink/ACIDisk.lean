import ZilberPink.ACIComparison
import ZilberPink.ACIInner
import ZilberPink.ACIAnnulus

/-!
# A uniform disk estimate for Hodge metrics

An initial bound holds by continuity in every
real direction. Paired harmonic comparison
improves it on a smaller disk. Comparison for
a negative power then doubles the initial radius.
-/

namespace ZilberPink.Coordinates.DiskMetric

open FixedPart PuncturedLine Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}

def Controlled (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) (s : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ s → ∀ v, star v = v → sq w a Q (H z) v ≤ 5/4 * sq w a Q (H 0) v

theorem Controlled.inner {s : ℝ} (h : Controlled w a Q H s) (hs : 0 < s)
    (ha : ∀ z, ‖z‖ ≤ s → ∀ᶠ t in 𝓝 z, HorizontalAt w a Q H t)
    (v : Vec r) (hv : star v = v) (hn : v ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ innerRatio*s) :
    sq w a Q (H z) v / sq w a Q (H 0) v ≤ 6/5 := by
  have hb := (ha 0 (by simpa using hs.le)).self_of_nhds.1
  have hp := sq_pos hb hn
  refine paired_inner hs (fun t ht => disk_ratio (ha t ht) v hv hp)
    (fun t ht => disk_ratio (ha t ht) _ (dual_real hb hv) hp) ?_ ?_ hz
  · exact (congrArg (fun u => u / sq w a Q (H 0) v) (sq_dual hb hv)).trans (div_self hp.ne')
  intro t ht
  refine ⟨(div_le_iff₀ hp).mpr (h _ ht.le v hv),?_⟩
  rw [← add_div]
  exact (div_le_iff₀ hp).mpr (paired_bound hb (ha _ ht.le).self_of_nhds.1 (h _ ht.le) v hv)

theorem exists_doubling (w : ℤ) (a : Fin r → ℤ) :
    ∃ L : ℝ, 2 < L ∧ ∀ (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) (s : ℝ), 0 < s →
      (∀ z, ‖z‖ ≤ L*s → ∀ᶠ t in 𝓝 z, HorizontalAt w a Q H t) →
      Controlled w a Q H s → Controlled w a Q H (2*s) := by
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,he,hD⟩ := J.exists_good_pencil
  have he' := neg_neg_of_pos he
  have hlt : (5/4:ℝ)^(-e) < (6/5:ℝ)^(-e) := Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) he'
  obtain ⟨L,hL,h⟩ := exists_doubling_ratio innerRatio_pos innerRatio_lt hlt
  refine ⟨L,hL,fun Q H s hs ha hb z hz v hv => ?_⟩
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
      obtain ⟨hc,hm⟩ := disk_inverse (ha _ ht) J he hD v hv hn hp
      exact ⟨hc,hm,neg_nonpos.mpr (Real.rpow_nonneg (hu _ ht).le _)⟩
    intro t ht
    have hh : u t ≤ 6/5 := hb.inner hs (fun y hy => ha y (hy.trans hsL)) v hv hn ht
    have ht' := ht.trans ((mul_lt_of_lt_one_left hs innerRatio_lt).le.trans hsL)
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos (hu t ht') hh he'.le)
  apply (div_le_iff₀ hp).mp
  by_contra! hh
  exact (Real.rpow_lt_rpow_of_neg (by norm_num) hh he').not_ge (neg_le_neg_iff.mp hbound)

theorem exists_disk_bound (w : ℤ) (a : Fin r → ℤ) :
    ∃ L : ℝ, 2 < L ∧ ∀ (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) (s : ℝ), 0 < s →
      (∀ z, ‖z‖ ≤ L*s → ∀ᶠ t in 𝓝 z, HorizontalAt w a Q H t) → Controlled w a Q H s := by
  obtain ⟨L,hL,h⟩ := exists_doubling w a
  have hpos : 0 < L := by linarith only [hL]
  refine ⟨L,hL,fun Q H s hs ha => ?_⟩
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
      have hh' := h Q H (t/2) (half_pos ht) (fun z hz =>
        ha z (hz.trans (mul_le_mul_of_nonneg_left hh hpos.le))) (ih _ (half_pos ht) hh he)
      rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh'
  obtain ⟨n,hn⟩ := exists_nat_gt (s/d)
  exact hi n s hs le_rfl ((div_lt_iff₀ hd).mp hn)

end ZilberPink.Coordinates.DiskMetric
