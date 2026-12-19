import ZilberPink.NAFrame
import ZilberPink.NGEnvelope
import ZilberPink.NPMaximum
import ZilberPink.HorizontalRank
import ZilberPink.CompactCurve

/-!
# Attaining a maximum for a vector with finite orbit

At the center of each curve test choose a path achieving
the maximum. Its continuation in the chosen marking
supports the envelope from below throughout the germ.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {D : Pencil V.weight V.label} {x z : X} {v : Vec r}

omit [IrreducibleSpace X] in
theorem plot_stationary_pencil (hD : D.Good) {d : ℕ} {f : Vec d → X} (hf : M.Plot f)
    (hi : f 0 ∈ V.patch x) (hr : star v = v) (hn : v ≠ 0) {b : Vec d → ℂ} (hb : AnalyticAt ℂ b 0)
    (hm : IsLocalMax (fun t => D.potential (V.Q x) (V.H x (f t)) v + (b t).re) 0) :
    ∀ᶠ t in 𝓝 0, (∀ p ∈ D.edges, (projector V.label (V.H x (f t)) p).mulVec v =
      (projector V.label (V.H x (f 0)) p).mulVec v) ∧ (b t).re = (b 0).re := by
  have hp := hf.eventually_of_near (V.openPatch _ _ hi)
  obtain ⟨F, hF⟩ := V.transversality x _ f hf hp
  obtain ⟨G, h₀, hG, _⟩ := hF.normalized (V.polarized _ _ hi).basis
  exact hD.frame_stationary hG h₀ (V.eventually_horizontalFrame hf hi hG)
    (hp.mono fun t h => V.polarized x (f t) h) hr hn hb hm

theorem near_stationary_pencil (hs : M.Smooth) (hD : D.Good) (hr : star v = v) (hn : v ≠ 0)
    (hm : M.Near x fun y => D.potential (V.Q x) (V.H x y) v ≤ D.potential (V.Q x) (V.H x x) v) :
    M.Near x fun y => ∀ p ∈ D.edges, (projector V.label (V.H x y) p).mulVec v =
      (projector V.label (V.H x x) p).mulVec v := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hi : P.g 0 ∈ V.patch x := P.center.symm ▸ V.covers x
  have hm' : IsLocalMax (fun t => D.potential (V.Q x) (V.H x (P.g t)) v + (0 : ℂ).re) 0 := by
    filter_upwards [P.plot.eventually_of_near (P.center.symm ▸ hm)] with t ht
    simpa only [Complex.zero_re, add_zero, P.center] using ht
  have he := V.plot_stationary_pencil hD P.plot hi hr hn (b := fun _ => 0) analyticAt_const hm'
  apply P.near_of_eventually
  simpa only [P.center] using he.mono (fun _ h => h.1)

theorem exists_max_potential (hs : M.Smooth) (hD : D.Good) (hr : star v = v) (hn : v ≠ 0)
    (hv : V.FiniteMonodromyOrbit z v) :
    ∃ (x : X) (γ : Path (M.point x) (M.point z)), ∀ (y : X) (η : Path (M.point y) (M.point z)),
      V.transportPotential D η v ≤ V.transportPotential D γ v := by
  obtain ⟨H, hc, hH⟩ := V.exists_continuous_max_potential hs hD hr hn hv
  have hb (x : X) : H x ≤ 0 := by
    obtain ⟨γ, hγ⟩ := (hH x).1
    exact hγ.symm.le.trans (D.potential_nonpos hD (V.polarized_transportedFrame γ) hr hn)
  have he : ∃ x, ∀ y, H y ≤ H x := by
    refine M.exists_maximum_of_plot_max hc ⟨0, hb⟩ ?_
    intro f hf b hba hm
    let x := f 0
    obtain ⟨γ, hγ⟩ := (hH x).1
    let u := (V.transportChange γ).v.mulVec v
    let g := fun t => D.potential (V.Q x) (V.H x (f t)) u
    have h₀ : g 0 = H (f 0) := (V.transportPotential_eq D γ v).symm.trans hγ
    have hle : ∀ᶠ t in 𝓝 0, g t ≤ H (f t) := by
      filter_upwards [hf.eventually_of_near (V.open_connectedPatch hs x x (V.mem_connectedPatch x))] with t ht
      obtain ⟨η, he⟩ := V.realizes_potential D ht γ v
      exact he.symm.le.trans ((hH _).2 ⟨η, rfl⟩)
    have hm' : IsLocalMax (fun t => g t + (b t).re) 0 := by
      filter_upwards [hle, hm] with t ht hm
      change g t + (b t).re ≤ g 0 + (b 0).re
      rw [h₀]
      exact (add_le_add ht le_rfl).trans hm
    have hstat := V.plot_stationary_pencil hD hf (V.covers x)
      ((V.transportChange γ).real_mulVec_v hr) ((V.transportChange γ).mulVec_v_ne_zero hn) hba hm'
    filter_upwards [hle, hm, hstat] with t ht hm he
    have he' : g t = g 0 := D.potential_congr he.1
    exact le_antisymm hm (add_le_add ((he'.trans h₀).symm.le.trans ht) he.2.symm.le)
  obtain ⟨x, hx⟩ := he
  obtain ⟨γ, hγ⟩ := (hH x).1
  exact ⟨x, γ, fun y η => (((hH y).2 ⟨η, rfl⟩).trans (hx y)).trans_eq hγ.symm⟩

end ZilberPink.Coordinates.Variation
