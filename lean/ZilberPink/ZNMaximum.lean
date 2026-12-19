import ZilberPink.ZNCurve
import ZilberPink.ZMPotential
import ZilberPink.NBGerm

/-!
# Comparison on lifts of holomorphic curves

Continuity of the potential is only needed along
the curve. The horizontal frame of the plot gives
this continuity even on a singular ambient base.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PathCover FixedPart SplitAnalytic
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {D : Pencil V.weight V.label} (hD : D.Good)
    {v : Vec r} (hv : star v = v) (hn : v ≠ 0)

include hD hv hn

theorem plot_continuousAt_potential {d : ℕ} {f : Vec d → X} (hf : M.Plot f)
    {x : X} (hi : f 0 ∈ V.patch x) :
    ContinuousAt (fun t => D.potential (V.Q x) (V.H x (f t)) v) 0 := by
  have hp := hf.eventually_of_near (V.openPatch _ _ hi)
  obtain ⟨F,hF⟩ := V.transversality x _ f hf hp
  have hc : ContinuousAt F 0 := continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => (hF.analytic i j).continuousAt
  have ht : ContinuousAt (fun t => D.total (V.Q x) (V.H x (f t)) v) 0 :=
    D.continuousAt_total fun p _ => continuousAt_projector hc hF.flags
      (hp.mono fun t hh => V.polarized _ _ hh) p
  have h := (hD _ _ (V.polarized x _ hi) v hv hn).1
  exact (Real.hasDerivAt_rpow_const (p := -D.e) (Or.inl h.ne')).neg.continuousAt.comp_of_eq ht rfl

variable {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) {w : Y}

theorem cover_curve_comparison {L : ℂ → Total w} {z : ℂ} (hc : ContinuousAt L z)
    (ha : M.HolomorphicCurveAt (fun t => M.value (e (L t).proj)) z) :
    ContinuousAt (V.coverPotential D e v ∘ L) z ∧
      PuncturedLine.MaximumGerm (V.coverPotential D e v ∘ L) z := by
  let a := fun t : Vec 1 => z + t 0
  let c := fun (w : ℂ) (_ : Fin 1) => w - z
  have ha₀ : a 0 = z := add_zero _
  have hc₀ : c z = 0 := funext fun _ => sub_self z
  have ha' : AnalyticAt ℂ a 0 := analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id _)
  have ht : Tendsto a (𝓝 0) (𝓝 z) := by simpa only [ha₀] using ha'.continuousAt.tendsto
  have ht' : Tendsto c (𝓝 z) (𝓝 0) := by
    have hh : Continuous c := continuous_pi fun _ => continuous_id.sub continuous_const
    simpa only [hc₀] using hh.tendsto z
  let f := fun t => M.value (e (L (a t)).proj)
  have hf : M.Plot f := ha.plot
  let A := V.arcChange e (L z).path
  let u := A.l.mulVec v
  have hu : star u = u := by dsimp only [u]; rw [A.star_mulVec_l,hv]
  have hu' : u ≠ 0 := (A⁻¹).mulVec_v_ne_zero hn
  let x := M.value (e (L z).proj)
  have h₀ : f 0 = x := by unfold f; rw [ha₀]
  let g := V.coverPotential D e (z := w) v ∘ L
  have he : ∀ᶠ t in 𝓝 0, g (a t) = D.potential (V.Q x) (V.H x (f t)) u :=
    (hc.tendsto.comp ht).eventually (V.coverPotential_near D _ v (L z))
  have he₀ : g z = D.potential (V.Q x) (V.H x (f 0)) u := by simpa only [ha₀] using he.self_of_nhds
  have hi : f 0 ∈ V.patch x := h₀.symm ▸ V.covers x
  constructor
  · have hh : ContinuousAt (g ∘ a) 0 :=
      (V.plot_continuousAt_potential hD hu hu' hf hi).congr_of_eventuallyEq he
    have ha'' := hh.tendsto.comp ht'
    change Tendsto g (𝓝 z) (𝓝 (g z))
    simpa [Function.comp_def,a,c] using ha''
  intro b hb hm
  have hm' : IsLocalMax (fun t => D.potential (V.Q x) (V.H x (f t)) u + (b (a t)).re) 0 := by
    filter_upwards [he,ht.eventually hm] with t hh hm
    change D.potential _ _ _ + (b (a t)).re ≤ D.potential _ _ _ + (b (a 0)).re
    rw [← hh,← he₀,ha₀]
    exact hm
  have h := V.plot_stationary_pencil hD hf hi hu hu' (hb.comp_of_eq ha' ha₀) hm'
  filter_upwards [ht'.eventually h,ht'.eventually he] with t h he
  have hct : a (c t) = t := by simp [a,c]
  have hv' := (he.trans (D.potential_congr h.1)).trans he₀.symm
  rw [hct] at hv'
  have hb' : (b t).re = (b z).re := by simpa only [Function.comp_apply,ha₀,hct] using h.2
  exact congrArg₂ (· + ·) hv' hb'

end ZilberPink.Coordinates.Variation
