import ZilberPink.WeilDiskPair
import ZilberPink.WeilDiskHarmonic
import ZilberPink.ACIDisk

/-!
# Refining disk distortion

A uniform relative upper bound on real vectors gives the same lower
bound by duality. Harmonic approximation improves that bound on a
smaller concentric disk.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {R δ : ℝ}

def Distortion (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (R δ : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ R → ∀ v, star v = v → sq w a Q (H z) v ≤ (1+δ) * sq w a Q (H 0) v

def OnDisk (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (R : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ R → ∀ᶠ t in 𝓝 z, PuncturedLine.HorizontalAt w a Q H t

theorem OnDisk.mono (h : OnDisk w a Q H R) {s : ℝ} (hs : s ≤ R) :
    OnDisk w a Q H s := fun z hz => h z (hz.trans hs)

theorem OnDisk.center (h : OnDisk w a Q H R) (hr : 0 < R) :
    Polarized w a Q (H 0) := (h 0 (by simpa using hr.le)).self_of_nhds.1

noncomputable def displacement (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (v : Vec r) (z : ℂ) : ℝ := sq w a Q (H z) v / sq w a Q (H 0) v - 1

theorem distortion_of_displacement (hb : Polarized w a Q (H 0))
    (h : ∀ z, ‖z‖ ≤ R → ∀ v, star v = v → v ≠ 0 → displacement w a Q H v z ≤ δ) :
    Distortion w a Q H R δ := by
  intro z hz v hv
  by_cases hn : v = 0
  · simp [hn,sq,MetricCompact.quadratic]
  have he := h z hz v hv hn
  unfold displacement at he
  exact (div_le_iff₀ (sq_pos hb hn)).mp (by linarith only [he])

theorem Distortion.approx (h : Distortion w a Q H R δ) (hh : OnDisk w a Q H R)
    (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1/4) {v : Vec r} (hv : star v = v) (hn : v ≠ 0) :
    ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧ ∀ z, ‖z‖ ≤ R →
      |(b z).re - (b 0).re - displacement w a Q H v z| ≤ 5/2*δ^2 ∧
      (b z).re - (b 0).re ≤ 8*δ*(‖z‖/R) := by
  have hb := hh.center hr
  have hp := sq_pos hb hn
  obtain ⟨b,hb',he⟩ := paired_approx hr (sq_pos_of_pos hd)
    (fun z hz => disk_ratio (hh z hz) v hv hp)
    (fun z hz => disk_ratio (hh z hz) _ (dual_real hb hv) hp) (by
      intro z hz
      have hc := (hh z hz).self_of_nhds.1
      rw [← add_div]
      exact ⟨(le_div_iff₀ hp).mpr (paired_lower hb hc v hv),
        (div_le_iff₀ hp).mpr (paired_quadratic hb hc hd hd' (h z hz) v hv)⟩)
  have h₀ := he 0 (by simpa using hr.le)
  rw [div_self hp.ne'] at h₀
  have hu (z : ℂ) (hz : ‖z‖ ≤ R) : (b z).re - (b 0).re ≤ 2*δ := by
    have ht := (div_le_iff₀ hp).mpr (h z hz v hv)
    linarith only [(he z hz).2,h₀.1,ht,hd,mul_le_mul_of_nonneg_right hd' hd.le]
  refine ⟨b,hb',fun z hz => ⟨?_, (harmonic_upper hr (by positivity) hb' hu hz).trans_eq (by ring)⟩⟩
  unfold displacement
  rw [abs_le]
  constructor <;> linarith only [h₀.1,h₀.2,(he z hz).1,(he z hz).2]

theorem Distortion.refine_bound (h : Distortion w a Q H R δ) (hh : OnDisk w a Q H R)
    (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    Distortion w a Q H (R/64) (3*δ/4) := by
  apply distortion_of_displacement (hh.center hr)
  intro z hz v hv hn
  obtain ⟨b,_,he⟩ := h.approx hh hr hd hd' hv hn
  obtain ⟨ha,hb⟩ := he z (by linarith only [hr,hz])
  have hx : ‖z‖/R ≤ 1/64 := (div_le_iff₀ hr).mpr (by linarith only [hz])
  linarith only [(abs_le.mp ha).1,hb,mul_le_mul_of_nonneg_right hx hd.le,
    mul_le_mul_of_nonneg_right hd' hd.le]

end ZilberPink.Coordinates.DiskMetric
