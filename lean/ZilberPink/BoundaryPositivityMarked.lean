import ZilberPink.BoundaryPositivityReturns
import ZilberPink.BoundaryPositivityContinuation
import ZilberPink.BoundaryPositivityComparison

/-! Construction of the comparison in an analytic family from a
marked intertwiner and equal framed returns on a generating system. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set LogDegree Fuchsian.DiskFlow Fuchsian.Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E}
  {A B : ℂ × E → Mat r} {D : Set ℂ} [PathConnectedSpace D] {x : D} {S : Set (Path x x)} {M : E → Mat r}

theorem exists_marked (ho : IsOpen D) (hs : Generates S) (hm : AnalyticAt ℂ M s) (hd : (M s).det ≠ 0)
    (ha : ∀ᶠ y in 𝓝 s, ∀ z ∈ D, AnalyticAt ℂ A (z,y) ∧ AnalyticAt ℂ B (z,y))
    (he : ∀ᶠ y in 𝓝 s, ∀ γ ∈ S, returnMatrix (fun z => B (z,y)) γ 1 * M y =
      M y * returnMatrix (fun z => A (z,y)) γ 1) :
    ∃ G : ℂ × E → Mat r, ∀ᶠ y in 𝓝 s, G (x.val,y) = M y ∧ ∀ z ∈ D, AnalyticAt ℂ G (z,y) ∧
      Between (fun t => A (t,y)) (fun t => B (t,y)) (fun t => G (t,y)) z ∧ (G (z,y)).det ≠ 0 := by
  classical
  let P := fun y (F : ℂ → Mat r) => F x.val = M y ∧ ∀ z ∈ D,
    Between (fun t => A (t,y)) (fun t => B (t,y)) F z ∧ (F z).det ≠ 0
  let J := fun y => if h : ∃ F, P y F then h.choose else 0
  have hh : ∀ᶠ y in 𝓝 s, P y (J y) := by
    filter_upwards [ha,he,(continuous_id.matrix_det.continuousAt.comp hm.continuousAt).eventually_ne hd]
      with y ha he hd
    have hA : AnalyticOnNhd ℂ (fun z => A (z,y)) D := fun z hz =>
      (ha z hz).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hB : AnalyticOnNhd ℂ (fun z => B (z,y)) D := fun z hz =>
      (ha z hz).2.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have h : ∃ F, P y F := exists_between ho hs hA hB hd he
    simpa only [J,dif_pos h] using h.choose_spec
  let G := fun p : ℂ × E => J p.2 p.1
  have h₀ : AnalyticAt ℂ (fun y => G (x.val,y)) s := hm.congr (hh.mono fun y hy => hy.1.symm)
  refine ⟨G,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hh,ha,h₀.eventually_analyticAt] with y hg ha hG
  have hc : IsPreconnected D := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have ht := analytic_horizontal hc x.property hG (fun z hz => (ha z hz).1) (fun z hz => (ha z hz).2)
    (fun z hz => ((continuous_fst.tendsto (z,y)).eventually (ho.eventually_mem hz) |>.and
      ((continuous_snd.tendsto (z,y)).eventually hg)).mono fun p hp => (hp.2.2 _ hp.1).1)
  exact ⟨hg.self_of_nhds.1,fun z hz => ⟨ht z hz,hg.self_of_nhds.2 z hz⟩⟩

theorem exists_marked_comparisons (ho : IsOpen D) (hD : D ∈ 𝓝[≠] (0:ℂ)) (hs : Generates S)
    (hm : AnalyticAt ℂ M s) (hd : (M s).det ≠ 0)
    (ha : ∀ᶠ y in 𝓝 s, ∀ z ∈ D, AnalyticAt ℂ A (z,y) ∧ AnalyticAt ℂ B (z,y))
    (he : ∀ᶠ y in 𝓝 s, ∀ γ ∈ S, returnMatrix (fun z => B (z,y)) γ 1 * M y =
      M y * returnMatrix (fun z => A (z,y)) γ 1)
    (hn : ∀ᶠ y in 𝓝 s, NormalAt (fun z => A (z,y)) 0 ∧ NormalAt (fun z => B (z,y)) 0) :
    ∃ G : ℂ × E → Mat r, Comparisons s A B G ∧
      (open scoped Matrix.Norms.Elementwise in ∀ᶠ p in 𝓝 (0,s), p.1 ≠ 0 → AnalyticAt ℂ G p) ∧
      (∀ᶠ y in 𝓝 s, G (x.val,y) = M y ∧ ∀ z ∈ D,
        Between (fun t => A (t,y)) (fun t => B (t,y)) (fun t => G (t,y)) z ∧ (G (z,y)).det ≠ 0) := by
  obtain ⟨G,hG⟩ := exists_marked ho hs hm hd ha he
  refine ⟨G,?_,?_,hG.mono fun y hy => ⟨hy.1,fun z hz => (hy.2 z hz).2⟩⟩
  · filter_upwards [hn,hG] with y hn hg
    exact ⟨hn.1,hn.2,Filter.mem_of_superset hD fun z hz => (hg.2 z hz).2⟩
  filter_upwards [(continuous_fst.tendsto ((0:ℂ),s)).eventually (eventually_nhdsWithin_iff.mp hD),
    (continuous_snd.tendsto ((0:ℂ),s)).eventually hG] with p hp hg hn
  have h (i j) := ((entry i j).analyticAt _).comp (hg.2 _ (hp hn)).1
  open scoped Matrix.Norms.Elementwise in
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => h i j

end
end ZilberPink.Coordinates.BoundaryPositivity
