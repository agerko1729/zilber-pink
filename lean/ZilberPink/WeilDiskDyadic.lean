import ZilberPink.WeilDiskDistortion

/-!
# Lipschitz control from harmonic approximants

At half the radius the distortion halves. The difference of the new
and old harmonic approximants has size quadratic in that distortion,
so Schwarz's lemma gives a summable increment in slope.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {R δ : ℝ}

private def Approximation (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (R δ : ℝ) : Prop :=
  ∀ v, star v = v → v ≠ 0 → ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧ ∀ z, ‖z‖ ≤ R →
    |(b z).re - (b 0).re - displacement w a Q H v z| ≤ 3*δ^2 ∧
    (b z).re - (b 0).re ≤ δ*(1-80*δ)*(‖z‖/R)

private theorem Approximation.half (h : Approximation w a Q H R δ) (hh : OnDisk w a Q H R)
    (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1/256) :
    Approximation w a Q H (R/2) (δ/2) := by
  have ha : 0 ≤ δ*(1-80*δ) := mul_nonneg hd.le (by linarith only [hd'])
  have ht : Distortion w a Q H (R/2) (δ/2) := by
    apply distortion_of_displacement (hh.center hr)
    intro z hz v hv hn
    obtain ⟨b,_,he⟩ := h v hv hn
    obtain ⟨hl,hu⟩ := he z (hz.trans (half_le_self hr.le))
    have hx : ‖z‖/R ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith only [hz])
    linarith only [(abs_le.mp hl).1,hu,mul_le_mul_of_nonneg_left hx ha,_root_.sq_nonneg δ]
  intro v hv hn
  obtain ⟨b,hb,he⟩ := h v hv hn
  obtain ⟨c,hc,hc'⟩ := ht.approx (hh.mono (half_le_self hr.le)) (half_pos hr)
    (half_pos hd) (by linarith only [hd']) hv hn
  have hcb (z : ℂ) (hz : ‖z‖ ≤ R/2) : (c z - b z).re - (c 0 - b 0).re ≤ 4*δ^2 := by
    rw [Complex.sub_re,Complex.sub_re]
    linarith only [(abs_le.mp (he z (hz.trans (half_le_self hr.le))).1).1,
      (abs_le.mp (hc' z hz).1).2,_root_.sq_nonneg δ]
  refine ⟨c,hc,fun z hz => ⟨(hc' z hz).1.trans (by gcongr; norm_num),?_⟩⟩
  have hu := harmonic_upper (half_pos hr) (show 0 < 4*δ^2 by positivity)
    (fun z => (hc z).sub (hb z)) hcb hz
  have hy : ‖z‖ / (R/2) = 2*(‖z‖/R) := by ring
  simp only [Pi.sub_apply,Complex.sub_re,hy] at hu
  rw [hy]
  have hx : 0 ≤ δ^2 * (‖z‖/R) := by positivity
  linarith only [hu,(he z (hz.trans (half_le_self hr.le))).2,hx]

private theorem Approximation.slope (n : ℕ) (h : Approximation w a Q H R δ)
    (hh : OnDisk w a Q H R) (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1/256)
    {v : Vec r} (hv : star v = v) (hn : v ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ R)
    (hl : R ≤ (n : ℝ)*‖z‖) : displacement w a Q H v z ≤ δ*(‖z‖/R) := by
  induction n generalizing R δ with
  | zero => simp only [Nat.cast_zero,zero_mul] at hl; exact (hr.not_ge hl).elim
  | succ n ih =>
    by_cases hs : ‖z‖ ≤ R/2
    · have hy : R/2 ≤ (n : ℝ)*‖z‖ := by
        rw [Nat.cast_succ,add_mul,one_mul] at hl
        linarith only [hs,hl]
      exact (ih (h.half hh hr hd hd') (hh.mono (half_le_self hr.le)) (half_pos hr)
        (half_pos hd) ((half_le_self hd.le).trans hd') hs hy).trans_eq (by ring)
    obtain ⟨b,_,he⟩ := h v hv hn
    obtain ⟨ht,hu⟩ := he z hz
    have hx : 1/2 ≤ ‖z‖/R := (le_div_iff₀ hr).mpr (by linarith only [hs])
    linarith only [(abs_le.mp ht).1,hu,mul_le_mul_of_nonneg_left hx (_root_.sq_nonneg δ),
      _root_.sq_nonneg δ]

theorem Distortion.slope (h : Distortion w a Q H R δ) (hh : OnDisk w a Q H R)
    (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1/256) {v : Vec r}
    (hv : star v = v) (hn : v ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ R/16) :
    displacement w a Q H v z ≤ ‖z‖/R := by
  by_cases h₀ : z = 0
  · simp [displacement,h₀,(sq_pos (hh.center hr) hn).ne']
  have ht : Approximation w a Q H (R/16) δ := by
    intro v hv hn
    obtain ⟨b,hb,he⟩ := h.approx hh hr hd (by linarith only [hd']) hv hn
    refine ⟨b,hb,fun y hy => ?_⟩
    obtain ⟨hp,hq⟩ := he y (by linarith only [hr,hy])
    refine ⟨hp.trans (by gcongr; norm_num),hq.trans ?_⟩
    have hu : 8 ≤ 16*(1-80*δ) := by linarith only [hd']
    convert mul_le_mul_of_nonneg_right hu (show 0 ≤ δ*(‖y‖/R) by positivity) using 1 <;> ring
  obtain ⟨n,hn'⟩ := exists_nat_gt (R/16 / ‖z‖)
  have ht' := ht.slope n (hh.mono (by linarith only [hr])) (by positivity) hd hd' hv hn hz
    ((div_lt_iff₀ (norm_pos_iff.mpr h₀)).mp hn').le
  refine ht'.trans ?_
  rw [show δ * (‖z‖ / (R/16)) = (16*δ)*(‖z‖/R) by ring]
  exact mul_le_of_le_one_left (by positivity) (by linarith only [hd'])

end ZilberPink.Coordinates.DiskMetric
