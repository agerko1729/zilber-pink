import ZilberPink.ZMPotential
import ZilberPink.YPLine
import ZilberPink.NBGerm

/-!
# Harmonic comparison on an analytic parameter curve

The potential of a flat vector pulled back to a
holomorphic arc obeys the local maximum principle
after addition of a harmonic germ.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Filter PathCover FixedPart
open scoped Topology

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) {w : punctured P}
    {D : Pencil V.weight V.label} (hD : D.Good) {v : Vec r} (hv : star v = v) (hn : v ≠ 0)

include hD hv hn

theorem cover_maximum {L : ℂ → Total w} {z : ℂ} (hc : ContinuousAt L z)
    (ha : AnalyticAt ℂ (fun t => (L t).proj.val) z) :
    PuncturedLine.MaximumGerm (V.coverPotential D (classicalLine P) v ∘ L) z := by
  intro b hb hm
  let a := fun t : Vec 1 => z + t 0
  let c := fun (w : ℂ) (_ : Fin 1) => w - z
  have ha₀ : a 0 = z := add_zero _
  have hc₀ : c z = 0 := funext fun _ => sub_self z
  have ha' : AnalyticAt ℂ a 0 := analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id _)
  have ht : Tendsto a (𝓝 0) (𝓝 z) := by simpa only [ha₀] using ha'.continuousAt.tendsto
  have ht' : Tendsto c (𝓝 z) (𝓝 0) := by
    have hh : Continuous c := continuous_pi fun _ => continuous_id.sub continuous_const
    simpa only [hc₀] using hh.tendsto z
  let f := fun t => (model P).value (classicalLine P (L (a t)).proj)
  have hf : (model P).Plot f := by
    refine ⟨0,Eventually.of_forall (fun _ => by simp),analyticAt_pi_iff.mpr fun i => ?_⟩
    fin_cases i
    · simpa [Function.comp_def] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec 1 => (1 : ℂ)) 0)
    have hh := ha.comp_of_eq ha' ha₀
    simp only [Function.comp_apply,chart_zero]
    exact hh
  let A := V.arcChange (classicalLine P) (L z).path
  let u := A.l.mulVec v
  have hu : star u = u := by dsimp only [u]; rw [A.star_mulVec_l,hv]
  have hu' : u ≠ 0 := (A⁻¹).mulVec_v_ne_zero hn
  let x := (model P).value (classicalLine P (L z).proj)
  have h₀ : f 0 = x := by unfold f; rw [ha₀]
  let g := V.coverPotential D (classicalLine P) (z := w) v ∘ L
  have he : ∀ᶠ t in 𝓝 0, g (a t) = D.potential (V.Q x) (V.H x (f t)) u :=
    (hc.tendsto.comp ht).eventually (V.coverPotential_near D _ v (L z))
  have he₀ : g z = D.potential (V.Q x) (V.H x (f 0)) u := by simpa only [ha₀] using he.self_of_nhds
  have hm' : IsLocalMax (fun t => D.potential (V.Q x) (V.H x (f t)) u + (b (a t)).re) 0 := by
    filter_upwards [he,ht.eventually hm] with t hh hm
    change D.potential _ _ _ + (b (a t)).re ≤ D.potential _ _ _ + (b (a 0)).re
    rw [← hh,← he₀,ha₀]
    exact hm
  have hi : f 0 ∈ V.patch x := h₀.symm ▸ V.covers x
  have h := V.plot_stationary_pencil hD hf hi hu hu' (hb.comp_of_eq ha' ha₀) hm'
  filter_upwards [ht'.eventually h,ht'.eventually he] with t h he
  have hct : a (c t) = t := by simp [a,c]
  have hv' := (he.trans (D.potential_congr h.1)).trans he₀.symm
  rw [hct] at hv'
  have hb' : (b t).re = (b z).re := by simpa only [Function.comp_apply,ha₀,hct] using h.2
  exact congrArg₂ (· + ·) hv' hb'

end ZilberPink.Coordinates.AffineLine
