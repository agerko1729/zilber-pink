import ZilberPink.AdherenceCurve
import ZilberPink.AdherenceTwists
import ZilberPink.AdherenceSlice

/-!
# Non-isolation on coordinate slices by approaching regular families
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {d : ℕ} (S : Set (Vec d)) (x : Vec d)

/-- The marking and the closed set can depend on the reference point.
There is no countability or uniformity restriction on the index of the twists. -/
structure ApproachingTwists where
  V : Set (Vec d)
  near : V ∈ 𝓝 x
  C : Set (Vec d)
  closed : IsClosed C
  center : x ∈ C
  fixes : ∀ z ∈ C, ∀ j, IsAlgebraic ℚ (x j) → z j = x j
  I : Type
  P : Vec d → I → ℂ
  continuous : ∀ i, ContinuousOn (fun t => P t i) (V ∩ C)
  detects : ∀ t ∈ V ∩ C, P t = P x → t ∈ S
  approaches : ∃ᶠ t in 𝓝 x, ∃ (L : ApproachingMap d) (a : L.A.M.Points),
    L.f a = t ∧ (∀ b, L.f b ∈ V → L.f b ∈ C) ∧
    ∀ i b, L.f b ∈ V → ∀ᶠ u in 𝓝 b, P (L.f u) i = P (L.f b) i

variable {S x} (B : ApproachingTwists S x)

theorem ApproachingTwists.on_sphere {r : ℝ} (hr : 0 < r)
    (hb : Metric.closedBall x r ⊆ B.V) :
    ∃ z ∈ S ∩ B.C, dist z x = r := by
  let K := Metric.closedBall x r ∩ B.C
  let W := Metric.ball x r
  have hk : IsCompact K := (isCompact_closedBall x r).inter_right B.closed
  have hw : W ⊆ B.V := fun _ h => hb (Metric.ball_subset_closedBall h)
  have hp : ContinuousOn B.P K := (continuousOn_pi.mpr B.continuous).mono fun _ h => ⟨hb h.1,h.2⟩
  have he : ∃ᶠ t in 𝓝 x, ExitsWith W K B.P t := by
    refine B.approaches.mono ?_
    rintro t ⟨L,a,rfl,hc,hl⟩
    letI := L.A.M.pathConnected_points
    letI := L.A.smooth.2.locPathConnected_points
    obtain ⟨b,hb⟩ := L.escapes (isCompact_closedBall x r)
    exact exitsWith_joint (W := W) (K := K) (P := B.P) L.f.continuous Metric.isOpen_ball
      (fun _ h => ⟨Metric.ball_subset_closedBall h,hc _ (hw h)⟩)
      ⟨b,fun h => hb (Metric.ball_subset_closedBall h)⟩ (fun i y h => hl i y (hw h)) a
  have hx : x ∈ K ∩ W := ⟨⟨Metric.mem_closedBall_self hr.le,B.center⟩,Metric.mem_ball_self hr⟩
  obtain ⟨z,⟨⟨hz,hc⟩,hz'⟩,he⟩ := match_on_boundary hx Metric.isOpen_ball hk hp he
  exact ⟨z,⟨B.detects z ⟨hb hz,hc⟩ he,hc⟩,
    le_antisymm (Metric.mem_closedBall.mp hz) (le_of_not_gt (fun hd => hz' (Metric.mem_ball.mpr hd)))⟩

theorem ApproachingTwists.frequently_other :
    ∃ᶠ z in 𝓝 x, z ∈ S ∩ B.C ∧ z ≠ x := by
  intro hn
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem B.near hn)
  obtain ⟨z,hz,he⟩ := B.on_sphere hr (fun _ h => (hb h).1)
  exact (hb (Metric.mem_closedBall.mpr he.le)).2 ⟨hz,dist_pos.mp (he.symm ▸ hr)⟩

include B in
theorem ApproachingTwists.not_isolated : ¬ IsolatedBySlice S x := by
  rintro ⟨k,i,ha,h⟩
  obtain ⟨z,⟨⟨hs,hc⟩,hn⟩,he⟩ := (B.frequently_other.and_eventually h).exists
  exact hn (he hs (funext fun j => B.fixes z hc (i j) (ha j)))

end
end ZilberPink.ComplexGerms
