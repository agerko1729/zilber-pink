import ZilberPink.ACBExtension
import ZilberPink.GenericRemovable

/-!
# The disk maximum principle across analytic exceptional sets

A single-valued polarized horizontal filtration extends across
isolated zeros. Each Hodge mass on such a disk is bounded by
its values on any surrounding circle of regular points.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Filter Set Metric FixedPart
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H K : ℂ → Mat r} {x : ℂ}

theorem HorizontalAt.congr (h : HorizontalAt w a Q H x) (he : H =ᶠ[𝓝 x] K) : HorizontalAt w a Q K x := by
  obtain ⟨hb,F,hF⟩ := h
  refine ⟨he.self_of_nhds ▸ hb,F,hF.analytic,?_,hF.horizontal⟩
  filter_upwards [(tendsto_center x).eventually he,hF.flags] with t ht h
  simpa only [Function.comp_apply,ht] using h

theorem horizontalAt_translate (b : ℂ) :
    HorizontalAt w a Q (fun z => H (b + z)) x ↔ HorizontalAt w a Q H (b + x) := by
  have he : (fun z => H (b+z)) ∘ center x = H ∘ center (b+x) := by
    funext t
    exact congrArg H (add_assoc ..).symm
  unfold HorizontalAt
  rw [he]

theorem horizontalAt_fill (h : ∀ᶠ z in 𝓝[≠] x, HorizontalAt w a Q H z) :
    ∃ B, HorizontalAt w a Q (Function.update H x B) x := by
  have hu : HorizontalDisk w a Q (fun z => H (x+z)) := by
    have hc : Tendsto (fun z : ℂ => x + z) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using (show Continuous (fun z : ℂ => x+z) by fun_prop).tendsto 0
    filter_upwards [self_mem_nhdsWithin,
      (hc.eventually (eventually_nhdsWithin_iff.mp h)).filter_mono nhdsWithin_le_nhds] with z hn hh
    exact (horizontalAt_translate x).mpr (hh (by simpa using hn))
  obtain ⟨F,_,hb,hF,_⟩ := hu.extension
  have he : Function.update (fun z => H (x+z)) 0 (F 0) = fun z => Function.update H x (F 0) (x+z) := by
    funext t
    by_cases hn : t = 0
    · subst t
      rw [add_zero,Function.update_self,Function.update_self]
    rw [Function.update_of_ne hn,Function.update_of_ne (show x+t ≠ x by simpa using hn)]
  have h' : HorizontalAt w a Q (Function.update (fun z => H (x+z)) 0 (F 0)) 0 :=
    ⟨by simpa using hb,_,hF⟩
  rw [he,horizontalAt_translate,add_zero] at h'
  exact ⟨F 0,h'⟩

theorem horizontalAt_fill_zeros {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {e : ℂ → ℂ} (he : AnalyticOnNhd ℂ e U) (hn : ∃ z ∈ U, e z ≠ 0)
    (h : ∀ z ∈ U, e z ≠ 0 → HorizontalAt w a Q H z) :
    ∃ K, (∀ z ∈ U, HorizontalAt w a Q K z) ∧ ∀ z, e z ≠ 0 → K z = H z := by
  classical
  have ht (z) (hz : z ∈ U) : ∀ᶠ y in 𝓝[≠] z, e y ≠ 0 := by
    apply (he z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    obtain ⟨y,hy,hy'⟩ := hn
    exact hy' (he.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz h hy)
  have hb (z) (hz : z ∈ U) : ∃ B, HorizontalAt w a Q (Function.update H z B) z :=
    horizontalAt_fill (((ho.eventually_mem hz).filter_mono nhdsWithin_le_nhds).and (ht z hz) |>.mono
      fun y hy => h y hy.1 hy.2)
  let K := fun z => if h : z ∈ U ∧ e z = 0 then (hb z h.1).choose else H z
  have hK (z) (h : e z ≠ 0) : K z = H z := dif_neg (fun hh => h hh.2)
  refine ⟨K,fun z hz => ?_,hK⟩
  by_cases hz' : e z ≠ 0
  · exact (h z hz hz').congr (((he z hz).continuousAt.eventually_ne hz').mono fun y hy => (hK y hy).symm)
  apply (hb z hz).choose_spec.congr
  filter_upwards [eventually_nhdsWithin_iff.mp (ht z hz)] with y hy
  by_cases hn : y = z
  · subst y
    simp [K,hz,not_ne_iff.mp hz']
  rw [Function.update_of_ne hn,hK _ (hy hn)]

theorem disk_mass_le {e : ℂ → ℂ} (he : AnalyticOnNhd ℂ e (ball 0 1)) (hn : e 0 ≠ 0)
    (h : ∀ z ∈ ball 0 1, e z ≠ 0 → HorizontalAt w a Q H z)
    (v : Vec r) (p : ℤ) {s m : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hm : ∀ z : ℂ, ‖z‖ = s → e z ≠ 0 ∧ mass w a Q (H z) v p ≤ m) : mass w a Q (H 0) v p ≤ m := by
  obtain ⟨K,hK,heq⟩ := horizontalAt_fill_zeros isOpen_ball (convex_ball _ _).isPreconnected he
    ⟨0,mem_ball_self zero_lt_one,hn⟩ h
  let u := fun z => mass w a Q (K z) v p
  have hu (z : ℂ) (hz : z ∈ closedBall 0 s) : ContinuousAt u z ∧ MaximumGerm u z :=
    disk_mass ((isOpen_ball.eventually_mem (closedBall_subset_ball hs' hz)).mono hK) v p
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 s).bddAbove_image (fun z hz => (hu z hz).1.continuousWithinAt)
  have ht : ∀ᶠ z in 𝓝[≠] (0:ℂ), u z ≤ m := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hs)] with z hz hz'
    refine le_on_puncturedDisk (u := u) (B := B) hs ?_ ?_ hz (by simpa using hz')
    · intro y _ hy
      have h : y ∈ closedBall 0 s := by simpa using hy
      exact ⟨(hu y h).1,(hu y h).2,hB (mem_image_of_mem _ h)⟩
    intro y hy
    simpa only [u,heq y (hm y hy).1] using (hm y hy).2
  rw [← heq 0 hn]
  exact le_of_tendsto (hu _ (mem_closedBall_self hs.le)).1.continuousWithinAt ht

end ZilberPink.Coordinates.PuncturedLine
