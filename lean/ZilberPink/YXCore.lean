import ZilberPink.YDAvoiding

/-!
# A compact core containing all disks used by the generators
-/

namespace ZilberPink.Energy.Cut

open Set Metric

def core (P : Finset ℂ) (R ε : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 4 * R ∧ ∀ p ∈ P, ε / 2 ≤ dist z p}

variable {P : Finset ℂ} {R ε : ℝ}

theorem core_compact : IsCompact (core P R ε) := by
  have he : core P R ε = closedBall 0 (4 * R) ∩ ⋂ p ∈ P, {z | ε / 2 ≤ dist z p} := by
    ext z
    simp [core]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem core_avoids (he : 0 < ε) : core P R ε ⊆ (P : Set ℂ)ᶜ := by
  intro z hz hp
  have h := hz.2 z hp
  rw [dist_self] at h
  exact (half_pos he).not_ge h

theorem infDist_lower (hn : P.Nonempty) {z : ℂ} (hg : ∀ p ∈ P, ε ≤ dist z p) :
    ε ≤ infDist z P := by
  obtain ⟨p, hp, he⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist hn z
  rw [he]
  exact hg p hp

theorem disk_core (hn : P.Nonempty) (hr : ∀ p ∈ P, ‖p‖ ≤ R) (he : 0 < ε)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * R) (hg : ∀ p ∈ P, ε ≤ dist z p) {δ : ℝ}
    (hδ : 0 < δ) (hb : δ ≤ 1 / 2) :
    (Disk.avoiding P δ z).region ⊆ core P R ε := by
  intro w hw
  have h : dist w z ≤ (Disk.avoiding P δ z).radius := hw
  rw [Disk.avoiding_radius hδ (he.trans_le (infDist_lower hn hg))] at h
  have hle (p : ℂ) (hp : p ∈ P) : dist w z ≤ dist z p / 2 := by
    calc
      _ ≤ δ * infDist z P := h
      _ ≤ (1 / 2) * dist z p := mul_le_mul hb (infDist_le_dist_of_mem hp) infDist_nonneg (by norm_num)
      _ = _ := by ring
  constructor
  · obtain ⟨p, hp⟩ := hn
    have h₁ := dist_triangle w z 0
    have h₂ := dist_triangle z 0 p
    rw [dist_zero_right, dist_zero_right] at h₁
    rw [dist_zero_right, dist_zero_left] at h₂
    linarith only [hz, h₁, h₂, hle p hp, hr p hp, norm_nonneg p]
  intro p hp
  have h₁ := dist_triangle z w p
  rw [dist_comm z w] at h₁
  linarith only [h₁, hg p hp, hle p hp]

end ZilberPink.Energy.Cut
