import ZilberPink.PeriodExcessBound
import ZilberPink.ACUInverse
import ZilberPink.ABABlock

/-! A point of orbit dimension zero is special at an immersive period chart. -/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) {x : B.X}

theorem special_point_of_period_dimensions (hx : V.pointOrbitRank x = 0)
    (h : ∀ Y : Subvariety B.X, x ∈ (Y : Set B.X) → sdim Y ≤ V.data.p Y) :
    point x ∈ V.data.special := by
  intro Y hY he
  have hh := V.domain_eq_smooth B.smooth hY.le he.symm
  rw [V.domain_point,hx] at hh
  have ht := (h Y (hY.le rfl)).trans (V.period_le_domain Y)
  have hd := sdim_strictMono B.smooth.1 hY
  rw [B.point_dim] at hd
  omega

theorem special_point_of_isolated_flag (hx : V.pointOrbitRank x = 0)
    (h : B.M.Near x (fun y => y ∈ V.flagFiber x x → y = x)) :
    point x ∈ V.data.special := by
  apply V.special_point_of_period_dimensions hx
  intro Y hy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (B.M.nonzero x)
  exact sub_nonpos.mp (V.subperiod_fiber_bound B.smooth hy (l := 0) Fin.elim0 hj
    (h.mono fun _ hz hp _ => hz hp))

theorem isolated_flag_of_immersive (L : B.M.LocalPlot univ x d) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hr : flagRank V.label F = d) :
    B.M.Near x (fun y => y ∈ V.flagFiber x x → y = x) := by
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  have hc := hF.flags.self_of_nhds
  obtain ⟨g,_,hg,U,hU,he⟩ := LowerGauge.exists_flag_inverse ha hc.1 hr
  have hp := ha.continuousAt.tendsto.eventually hU
  apply L.near_of_eventually
  filter_upwards [hg,hp,hF.flags] with t ht hu hf hy
  have h₀ : ∀ p, step V.label (F 0) p = step V.label (V.H x x) p := by
    simpa only [Function.comp_apply,L.center] using hc.2
  have hh := he (F 0) hp.self_of_nhds (F t) hu (fun p => (h₀ p).trans ((hy.2 p).trans (hf.2 p).symm))
  rw [hg.self_of_nhds,ht] at hh
  rw [←hh,L.center]

theorem special_point_of_immersive_flag (hx : V.pointOrbitRank x = 0)
    (L : B.M.LocalPlot univ x d) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hr : flagRank V.label F = d) :
    point x ∈ V.data.special :=
  V.special_point_of_isolated_flag hx (V.isolated_flag_of_immersive L hF hr)

open HodgeSum

theorem product_isolated_flag (hi : B.M.Near x (fun y => y ∈ V.flagFiber x x → y = x)) :
    let z : (B.product B).X := ⟨x,x⟩
    (B.product B).M.Near z (fun y => y ∈ (V.productSum V rfl).flagFiber z z → y = z) := by
  let z : (B.product B).X := ⟨x,x⟩
  have h₁ := (B.M.regular_fst B.M).preimage_near (y := z) hi
  have h₂ := (B.M.regular_snd B.M).preimage_near (y := z) hi
  refine (h₁.and h₂).mono fun y hy hf => ?_
  have he (p : ℤ) (v u : Vec r) :
      v ∈ step V.label (V.H x x) p ∧ u ∈ step V.label (V.H x x) p ↔
      v ∈ step V.label (V.H x y.snd) p ∧ u ∈ step V.label (V.H x y.fst) p := by
    have ht : step (Fin.append V.label V.label) (block (V.H x x) (V.H x x)) p =
        step (Fin.append V.label V.label) (block (V.H x y.snd) (V.H x y.fst)) p := hf.2 p
    simpa only [mem_step,left_append,right_append] using Set.ext_iff.mp ht (Fin.append v u)
  have hz (t : B.X) (p : ℤ) : (0 : Vec r) ∈ step V.label (V.H x t) p :=
    ⟨0,fun _ _ => rfl,Matrix.mulVec_zero _⟩
  apply ProjectiveModel.Product.ext
  · refine hy.1 ⟨hf.1.2,fun p => Set.ext fun v => ?_⟩
    simpa only [hz,true_and] using he p 0 v
  refine hy.2 ⟨hf.1.1,fun p => Set.ext fun v => ?_⟩
  simpa only [hz,and_true] using he p v 0

theorem product_domain_of_isolated_flag (hi : B.M.Near x (fun y => y ∈ V.flagFiber x x → y = x))
    {Y : Subvariety (B.product B).X} (hy : ProjectiveModel.Product.mk x x ∈ (Y : Set (B.product B).X)) :
    sdim Y ≤ (V.productSum V rfl).data.a Y := by
  let W : Variation (B.product B).M (r+r) := V.productSum V rfl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ((B.product B).M.nonzero ⟨x,x⟩)
  have ht := W.subperiod_fiber_bound (B.product B).smooth hy (l := 0) Fin.elim0 hj
    ((V.product_isolated_flag hi).mono fun _ hz hp _ => hz hp)
  exact (sub_nonpos.mp ht).trans (W.period_le_domain Y)

theorem exists_open_special_points (hp : V.data.p (whole B.X) = sdim (whole B.X)) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, V.pointOrbitRank x = 0 → point x ∈ V.data.special := by
  obtain ⟨U,ho,hu,h⟩ := V.exists_open_fiber_bound B.smooth
  refine ⟨U,ho,hu,fun x hx ha => V.special_point_of_period_dimensions ha ?_⟩
  intro Y hy
  have ht := h Y ⟨x,hy,hx⟩
  omega

end
end ZilberPink.Coordinates.Variation
