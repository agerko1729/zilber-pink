import ZilberPink.LegendreReciprocalCurve

/-!
# Two independent elliptic transvections on the reciprocal curve

A loop around zero acts in the first summand alone. Interchanging
parameters by the inverse fractional transformation gives the
second loop around 1/2.
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Filter Coordinates AffineLine
open scoped Topology
noncomputable section

private def u : Line := of (1/4) (by norm_num [poles])

theorem first_loop (z : Line) : left.variation.HasUnipotentLoop right.variation z := by
  have ha (x : Line) : left.f x = 1 * coord x + 0 := by
    change coord x = _
    ring
  have ht : right.sheet u = .left := by
    change Patch.pick (F (1/4)) = .left
    norm_num [F,Patch.pick]
  have hi : F 0 ∈ (right.sheet u).region := by rw [ht]; norm_num [F,Patch.region]
  have hf : ContinuousAt F 0 := by unfold F; fun_prop (disch := norm_num)
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ h : t ∉ poles, of t h ∈ right.variation.patch u := by
    filter_upwards [hf.eventually ((right.sheet u).isOpen.mem_nhds hi)] with t he _
    exact he
  exact Parameter.loop_of_branch one_ne_zero ha (.inl (by norm_num)) he z

theorem second_loop (z : Line) : right.variation.HasUnipotentLoop left.variation z := by
  let A := PeriodSquare.parameter ((regular_first.comp regular_forward).comp regular_reverse)
  let B := PeriodSquare.parameter (regular_first.comp regular_reverse)
  have ha (x : Line) : A.f x = 1 * coord x + 0 := by
    change F (G (coord x)) = _
    rw [F_G (coord_notMem x),one_mul,add_zero]
  have ht : B.sheet u = .middle := by
    change Patch.pick (G (1/4)) = .middle
    norm_num [G,Patch.pick]
  have hi : G 0 ∈ (B.sheet u).region := by
    rw [ht,show G 0 = 1/2 by norm_num [G]]
    exact cut_half
  have hf : ContinuousAt G 0 := by unfold G; fun_prop (disch := norm_num)
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ h : t ∉ poles, of t h ∈ B.variation.patch u := by
    filter_upwards [hf.eventually ((B.sheet u).isOpen.mem_nhds hi)] with t he _
    exact he
  have hh : (right.variation.pullback regular_reverse).HasUnipotentLoop
      (left.variation.pullback regular_reverse) u :=
    Parameter.loop_of_branch one_ne_zero ha (.inl (by norm_num)) he u
  obtain ⟨γ,hγ⟩ := (Variation.hasUnipotentLoop_iff_path _ _).mp hh
  rw [Variation.pullback_transportChange,Variation.pullback_transportChange] at hγ
  have hm := (right.variation.hasUnipotentLoop_iff_path left.variation).mpr ⟨regular_reverse.onPath γ,hγ⟩
  exact hm.change_point z

theorem ranks (z : Line) : system.monodromyDimension z = 6 ∧ system.data.p (whole Line) = 1 ∧
    system.data.a (whole Line) = 2 :=
  left.variation.independent_unipotent_ranks right.variation rfl (smooth _) (sdim_whole _).le
    (first_loop z) (second_loop z) z

theorem curve_ranks : PeriodSquare.pair.data.p curve = 1 ∧ PeriodSquare.pair.data.a curve = 2 := by
  rw [curve,← PeriodSquare.pair.pullback_period regular PeriodSquare.smooth_plane,
    ← (PeriodSquare.pair.pullback_ranks regular PeriodSquare.smooth_plane _).2,pullback_eq]
  exact (ranks u).2

theorem moving_ranks {z : Line} (D : system.MonodromySplit (smooth poles) z) :
    D.s = 6 ∧ D.moving.variation.data.p (whole Line) = 1 ∧ D.moving.variation.data.a (whole Line) = 2 ∧
      D.moving.variation.FullMonodromyLie (smooth poles) z :=
  left.variation.independent_unipotent_moving right.variation rfl (smooth _) (sdim_whole _).le
    (first_loop z) (second_loop z) D

end
end ZilberPink.Legendre.Reciprocal
