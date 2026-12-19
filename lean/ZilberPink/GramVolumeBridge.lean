import ZilberPink.GramVolumeCost
import ZilberPink.GramLeakParallel

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open GramLeak Matrix FrameTaylor
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {G : Type} [Group G] [Fintype G]
  (ρ : G →* Equiv.Perm I) (X Y : Frame I)

def overhead := (Fintype.card I)*Real.log 2/2 + ∑ g, leak ((ρ g)⁻¹.permMatrix ℂ) X Y

/-- The cost of reaching and leaving a parallel anchor is charged
once, independently of the complexity of the intertwining map. -/
theorem bridge {d l : ℕ} {T : Matrix (Modes I l) (Modes I d) ℂ}
    (hT : ∀ Z, Parallel ρ Z → T * gram (copies d Z) = gram (copies l Z) * T) :
    leak T (copies d X) (copies l Y) ≤ logVol T + (max d l:ℕ)*overhead ρ X Y := by
  obtain ⟨Z,hZ,hh,he⟩ := exists_anchor ρ X
  have hc := change_frame T (copies d X) (copies d Z) (copies l Y) (copies l Z)
  rw [identity_repeat,identity_repeat,leak_of_intertwine (hT Z hZ)] at hc
  have hx := mul_le_mul (Nat.cast_le.mpr (le_max_left d l) : (d:ℝ) ≤ ↑(max d l))
    (leak_to_larger hh) (leak_nonneg ..) (Nat.cast_nonneg _)
  have hy := mul_le_mul (Nat.cast_le.mpr (le_max_right d l) : (l:ℝ) ≤ ↑(max d l))
    (leak_from_anchor ρ X Y he) (leak_nonneg ..) (Nat.cast_nonneg _)
  unfold overhead
  linarith only [hc,hx,hy]

theorem bridge_double {d : ℕ} {T : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) ℂ}
    (hT : ∀ Z, Parallel ρ Z → leak T (double (copies d Z)) (double (copies d Z)) = logVol T) :
    leak T (double (copies d X)) (double (copies d Y)) ≤ logVol T + 2*d*overhead ρ X Y := by
  obtain ⟨Z,hZ,hh,he⟩ := exists_anchor ρ X
  have hc := change_frame T (double (copies d X)) (double (copies d Z)) (double (copies d Y)) (double (copies d Z))
  rw [identity_double,identity_double,hT Z hZ] at hc
  have hd : (0:ℝ) ≤ 2*d := by positivity
  have hx := mul_le_mul_of_nonneg_left (leak_to_larger hh) hd
  have hy := mul_le_mul_of_nonneg_left (leak_from_anchor ρ X Y he) hd
  unfold overhead
  linarith only [hc,hx,hy]

end
end ZilberPink.GramVolume
