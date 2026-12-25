import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import ZilberPink.CMGenericArithmetic
import ZilberPink.ModelConjugation.Secants

/-! # Derivatives of scaled secants -/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter
open scoped Topology
noncomputable section

/-- Derivatives take convergent scaled secants to convergent scaled
secants, even if the scalars themselves are unbounded. -/
theorem scaled_fderiv {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x v : E}
    {t : I → E} {c : I → ℂ} {l : Filter I} (hf : DifferentiableAt ℂ f x)
    (ht : Tendsto t l (𝓝 x)) (hv : Tendsto (fun i => c i • (t i - x)) l (𝓝 v)) :
    Tendsto (fun i => c i • (f (t i) - f x)) l (𝓝 (fderiv ℂ f x v)) := by
  have h : Tendsto (fun i => t i - x) l (𝓝 0) := by simpa using ht.sub_const x
  simpa only [add_sub_cancel] using
    (hf.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim h (Eventually.of_forall fun _ => mem_univ _) hv

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Lifting a limiting velocity to the parameters of a chart

The inverse chart is only needed on the classical germ through the
point. Differentiating it there transports normalized secants back
to parameter space, where the period frame is holomorphic.
-/

namespace ZilberPink.Coordinates.ModelConjugation.Secants
open Set Filter
open scoped Topology
noncomputable section
variable {B : ModelObj} {x : B.X} {d : ℕ}
  (L : B.M.ImmersedPlot (whole B.X) x d) (j : Fin B.n) (hj : B.M.rep x j ≠ 0)

theorem eventually_near {I : Type} {l : Filter I} {u : I → B.X} {P : B.X → Prop}
    (hu : Tendsto (B.M.point ∘ u) l (𝓝 (B.M.point x))) (h : B.M.Near x P) : ∀ᶠ i in l, P (u i) :=
  hu.eventually ((B.M.eventually_point_iff x (P ∘ B.M.value)).mpr h)

private def invChart (v : Vec B.n) := L.q (fun i => v i / v L.j)
def lift := fderiv ℂ (invChart L) (B.M.chart j x)

include hj in
theorem lift_limit {I : Type} {l : Filter I} [l.NeBot] {u : I → B.X} {c : I → ℂ} {v : Vec B.n}
    (hu : Tendsto (B.M.point ∘ u) l (𝓝 (B.M.point x)))
    (hv : Tendsto (fun t => c t • (B.M.chart j (u t) - B.M.chart j x)) l (𝓝 v)) :
    fderiv ℂ (B.M.chart j ∘ L.g) 0 (lift L j v) = v ∧
      ∃ a : I → Vec d, Tendsto a l (𝓝 0) ∧ (∀ᶠ t in l, L.g (a t) = u t) ∧
        Tendsto (fun t => c t • a t) l (𝓝 (lift L j v)) := by
  let F := fun (v : Vec B.n) (i : Fin B.n) => v i / v L.j
  have he {y} (hy : B.M.rep y j ≠ 0) : F (B.M.chart j y) = B.M.chart L.j y :=
    funext fun _ => div_div_div_cancel_right₀ hy _ _
  have h₀ : invChart L (B.M.chart j x) = 0 := (congrArg L.q (he hj)).trans L.origin
  have hn : B.M.rep x L.j ≠ 0 := (L.recovers.self (mem_univ _)).1
  have hf : AnalyticAt ℂ F (B.M.chart j x) := analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp analyticAt_id i).div (analyticAt_pi_iff.mp analyticAt_id L.j) (div_ne_zero hn hj)
  have hq : AnalyticAt ℂ (invChart L) (B.M.chart j x) := L.analytic.comp_of_eq hf (he hj)
  have ht : Tendsto (B.M.chart j ∘ u) l (𝓝 (B.M.chart j x)) := (B.M.continuousAt_chart hj).tendsto.comp hu
  let a := invChart L ∘ B.M.chart j ∘ u
  have ha : Tendsto a l (𝓝 0) := by rw [←h₀];exact hq.continuousAt.tendsto.comp ht
  have ha' : Tendsto (fun t => c t • a t) l (𝓝 (lift L j v)) := by
    simpa only [a,lift,Function.comp_apply,h₀,sub_zero] using scaled_fderiv hq.differentiableAt ht hv
  have hr : ∀ᶠ t in l, L.g (a t) = u t := by
    have h := (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj).and L.recovers
    filter_upwards [eventually_near hu h] with t ht
    change L.g (L.q (F (B.M.chart j (u t)))) = u t
    rw [he ht.1]
    exact (ht.2 (mem_univ _)).2
  have hg := L.plot.analytic_chart (j := j) (by rwa [L.center])
  have he' := scaled_fderiv hg.differentiableAt ha (show
    Tendsto (fun t => c t • (a t - 0)) l (𝓝 (lift L j v)) by simpa only [sub_zero] using ha')
  refine ⟨tendsto_nhds_unique he' ?_,a,ha,hr,ha'⟩
  refine hv.congr' ?_
  filter_upwards [hr] with t ht
  simp only [Function.comp_apply,ht,L.center]

end
end ZilberPink.Coordinates.ModelConjugation.Secants

/-! ## Reading secants in the two factors of a square -/

namespace ZilberPink.Coordinates.ModelConjugation.Secants
open Set Filter
open scoped Topology
noncomputable section
variable (B : ModelObj) {d r : ℕ}

abbrev pair (x y : B.X) : (B.product B).X := ⟨x,y⟩
def side (b : Bool) (z : (B.product B).X) : B.X := if b then z.fst else z.snd
theorem regular_side (b : Bool) : (B.product B).M.RegularInCharts B.M (side B b) := by
  cases b
  · exact B.M.regular_snd B.M
  · exact B.M.regular_fst B.M

def select (j : Fin B.n) (b : Bool) : Vec (B.product B).n →L[ℂ] Vec B.n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (if b then Segre.index i j else Segre.index j i)

theorem select_aut (j : Fin B.n) (b : Bool) (σ : ℂ ≃+* ℂ) (v : Vec (B.product B).n) :
    select B j b (σ ∘ v) = σ ∘ select B j b v := rfl

theorem select_chart (j : Fin B.n) (b : Bool) {z : (B.product B).X}
    (hz : (B.product B).M.rep z (Segre.index j j) ≠ 0) :
    select B j b ((B.product B).M.chart (Segre.index j j) z) = B.M.chart j (side B b z) := by
  obtain ⟨hl,hr⟩ := (B.M.segre_nonzero_iff B.M).mp hz
  cases b
  · exact B.M.segre_chart_row B.M hl
  · exact B.M.segre_chart_col B.M hr

theorem select_derivative (j : Fin B.n) (b : Bool) {g : Vec d → (B.product B).X}
    (hg : (B.product B).M.Plot g) (hj : (B.product B).M.rep (g 0) (Segre.index j j) ≠ 0) (v : Vec d) :
    select B j b (fderiv ℂ ((B.product B).M.chart (Segre.index j j) ∘ g) 0 v) =
      fderiv ℂ (B.M.chart j ∘ side B b ∘ g) 0 v := by
  let C := B.product B
  let i : Fin C.n := Segre.index j j
  have he : select B j b ∘ C.M.chart i ∘ g =ᶠ[𝓝 0] B.M.chart j ∘ side B b ∘ g :=
    (hg.eventually_of_near (C.M.near_of_isOpen (C.M.isOpen_chartDomain i) hj)).mono
      fun _ h => select_chart B j b h
  have h := (select B j b).hasFDerivAt.comp 0 (hg.analytic_chart hj).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq he.symm).fderiv.symm v

variable {B} {x : B.X} (L : B.M.ImmersedPlot (whole B.X) x d) (j : Fin B.n)
def liftPair : Vec (B.product B).n →L[ℂ] (Vec d × Vec d) :=
  ((lift L j).comp (select B j true)).prod ((lift L j).comp (select B j false))

private theorem lift_side {I : Type} {l : Filter I} [l.NeBot] {u : I → (B.product B).X} {c : I → ℂ}
    {v : Vec (B.product B).n} (hj : B.M.rep x j ≠ 0)
    (hu : Tendsto ((B.product B).M.point ∘ u) l (𝓝 ((B.product B).M.point (pair B x x))))
    (hv : Tendsto (fun t => c t • ((B.product B).M.chart (Segre.index j j) (u t) -
      (B.product B).M.chart (Segre.index j j) (pair B x x))) l (𝓝 v)) (b : Bool) :
    let w := select B j b v
    fderiv ℂ (B.M.chart j ∘ L.g) 0 (lift L j w) = w ∧
      ∃ a : I → Vec d, Tendsto a l (𝓝 0) ∧ (∀ᶠ t in l, L.g (a t) = side B b (u t)) ∧
        Tendsto (fun t => c t • a t) l (𝓝 (lift L j w)) := by
  let C := B.product B
  let i : Fin C.n := Segre.index j j
  let z := pair B x x
  have hi : C.M.rep z i ≠ 0 := (B.M.segre_nonzero_iff B.M).mpr ⟨hj,hj⟩
  have he : side B b z = x := by cases b <;> rfl
  have ha : ∀ᶠ t in l, C.M.rep (u t) i ≠ 0 :=
    eventually_near hu (C.M.near_of_isOpen (C.M.isOpen_chartDomain i) hi)
  have ht : Tendsto (B.M.point ∘ side B b ∘ u) l (𝓝 (B.M.point x)) := by
    have hh := ((regular_side B b).onPoints.continuous.tendsto (C.M.point z)).comp hu
    change Tendsto _ _ (𝓝 (B.M.point (side B b z))) at hh
    rwa [he] at hh
  apply lift_limit L j hj ht
  have hs := ((select B j b).continuous.tendsto v).comp hv
  refine hs.congr' ?_
  filter_upwards [ha] with t h
  change select B j b (c t • (C.M.chart i (u t) - C.M.chart i z)) = _
  rw [map_smul,map_sub,select_chart B j b h,select_chart B j b hi,he]
  rfl

theorem lift_pair (W : Variation (B.product B).M r) (hj : B.M.rep x j ≠ 0)
    {Y : Subvariety (B.product B).X} {v : Vec (B.product B).n}
    (h : Witness (B.product B) Y (Segre.index j j) (pair B x x) v) :
    let t := liftPair L j v
    (t.1 = t.2 → select B j true v = select B j false v) ∧
    ∃ (G : Set (Mat r)) (hG : RationalGroup G), W.markedGroup (pair B x x) (pair B x x) ⊆ G ∧
      Filtered.rank (parabolicSpace W.label (W.H (pair B x x) (pair B x x))) (lieSpace hG) ≤ W.data.a Y ∧
      t ∈ tangentConeAt ℂ {z : Vec d × Vec d | W.markedGroup (pair B x x) (pair B (L.g z.1) (L.g z.2)) ⊆ G} 0 := by
  obtain ⟨G,hG,hG₀,hr,u,c,hu,hg,hv⟩ := controlled W ((B.M.segre_nonzero_iff B.M).mpr ⟨hj,hj⟩) h
  obtain ⟨he,a,ha,hau,ha'⟩ := lift_side L j hj hu hv true
  obtain ⟨hf,b,hb,hbu,hb'⟩ := lift_side L j hj hu hv false
  refine ⟨fun h => he.symm.trans ((congrArg (fderiv ℂ (B.M.chart j ∘ L.g) 0) h).trans hf),G,hG,hG₀,hr,?_⟩
  refine mem_tangentConeAt_of_seq (𝓝[>] (0:ℝ)) c (fun s => (a s,b s)) (ha.prodMk_nhds hb) ?_
    (ha'.prodMk_nhds hb')
  filter_upwards [hg,hau,hbu] with s hs ha hb
  rw [zero_add]
  change W.markedGroup (pair B x x) (pair B (L.g (a s)) (L.g (b s))) ⊆ G
  rw [ha,hb]
  exact hs

end
end ZilberPink.Coordinates.ModelConjugation.Secants

/-!
## Transverse velocities at the conjugate of a specified center

Unlike the generic transfer of a horizontal leaf, the secant
construction keeps the center. Its different directions may start
out controlled by different rational groups.
-/

namespace ZilberPink.Coordinates.ModelConjugation.Secants
open Set Filter
open scoped Topology
open private twist from ZilberPink.ModelConjugation.Velocities
noncomputable section
variable {B : ModelObj} {d r : ℕ} {σ : ℂ ≃+* ℂ} {x y : B.X}
local notation "C" => B.product B

theorem transverse (A : Action (C) σ) {Y : Subvariety (C).X}
    {j : Fin B.n} (hj : B.M.rep x j ≠ 0) (he : A.e (pair B x x) = pair B y y)
    (hw : ∀ v, Witness (C) Y (Segre.index j j) (pair B x x) v →
      Witness (C) (A.var Y) (Segre.index j j) (pair B y y) (σ ∘ v))
    {g : Vec d → (C).X} (hg : (C).M.Plot g) (h₀ : g 0 = pair B x x)
    (hY : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set (C).X))
    (hi : Function.Injective (fderiv ℂ (fun t => B.M.chart j (g t).fst - B.M.chart j (g t).snd) 0))
    (L : B.M.ImmersedPlot (whole B.X) y d) (W : Variation (C).M r) :
    ∃ S : Submodule ℂ (Vec d × Vec d), Module.finrank ℂ S = d ∧
      (∀ z ∈ S, z.1 = z.2 → z = 0) ∧ ∀ z ∈ S,
      ∃ (G : Set (Mat r)) (hG : RationalGroup G), W.markedGroup (pair B y y) (pair B y y) ⊆ G ∧
        Filtered.rank (parabolicSpace W.label (W.H (pair B y y) (pair B y y))) (lieSpace hG) ≤ W.data.a (A.var Y) ∧
        z ∈ tangentConeAt ℂ {t : Vec d × Vec d | W.markedGroup (pair B y y) (pair B (L.g t.1) (L.g t.2)) ⊆ G} 0 := by
  let i : Fin (C).n := Segre.index j j
  let D := fderiv ℂ ((C).M.chart i ∘ g) 0
  let T := twist σ D
  let P := (liftPair L j).toLinearMap.comp T
  have hx : (C).M.rep (g 0) i ≠ 0 := by rw [h₀]; exact (B.M.segre_nonzero_iff B.M).mpr ⟨hj,hj⟩
  have hy : B.M.rep y j ≠ 0 := by
    have hh := (A.rep_ne i _).mpr hx
    rw [h₀,he] at hh
    exact ((B.M.segre_nonzero_iff B.M).mp hh).1
  have hd (v) (h : select B j true (D v) = select B j false (D v)) : v = 0 := by
    have ha (b) : DifferentiableAt ℂ (B.M.chart j ∘ side B b ∘ g) 0 :=
      (((regular_side B b).preservesPlots hg).analytic_chart (by
        rw [Function.comp_apply,h₀]
        cases b <;> exact hj)).differentiableAt
    apply hi
    change fderiv ℂ ((B.M.chart j ∘ side B true ∘ g) - (B.M.chart j ∘ side B false ∘ g)) 0 v = _
    rw [map_zero,fderiv_sub (ha true) (ha false),ContinuousLinearMap.sub_apply,sub_eq_zero]
    exact (select_derivative B j true hg hx v).symm.trans (h.trans (select_derivative B j false hg hx v))
  have ht (v) (h : select B j true (T v) = select B j false (T v)) : v = 0 := by
    change select B j true (σ ∘ D (σ.symm ∘ v)) = select B j false (σ ∘ D (σ.symm ∘ v)) at h
    rw [select_aut,select_aut] at h
    have h' := hd (σ.symm ∘ v) (funext fun k => σ.injective (congrFun h k))
    exact funext fun k => (map_eq_zero σ.symm).mp (congrFun h' k)
  have hsec (v) (hn : v ≠ 0) : Witness (C) (A.var Y) i (pair B y y) (T v) := by
    have hne : D (σ.symm ∘ v) ≠ 0 := by
      intro hh
      have ht' : T v = 0 := funext fun k => by
        change σ (D (σ.symm ∘ v) k) = 0
        rw [hh,Pi.zero_apply,map_zero]
      exact hn (ht v (by rw [ht',map_zero,map_zero]))
    have hu := witness_plot (B := C) hg hY hx (σ.symm ∘ v) hne
    rw [h₀] at hu
    exact hw _ hu
  have hk (v) (h : (P v).1 = (P v).2) : v = 0 := by
    by_contra hn
    exact hn (ht v ((lift_pair L j W hy (hsec v hn)).1 h))
  have hp : Function.Injective P := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v h =>
    hk v (by rw [h];rfl))
  refine ⟨P.range,by simpa using LinearMap.finrank_range_of_inj hp,?_,?_⟩
  · rintro _ ⟨v,rfl⟩ h
    rw [hk v h,map_zero]
  rintro _ ⟨v,rfl⟩
  by_cases hn : v = 0
  swap
  · exact (lift_pair L j W hy (hsec v hn)).2
  rw [hn,map_zero]
  let z := pair B y y
  have hz : z ∈ (A.var Y : Set (C).X) := by
    unfold z
    rw [←he,A.mem,←h₀]
    exact hY.self_of_nhds
  refine ⟨W.markedGroup z z,W.markedGroup_rational (W.covers z),Subset.rfl,
    (W.domain_isGreatest _).2 ⟨z,hz,rfl⟩,zero_mem_tangentConeAt (subset_closure ?_)⟩
  change W.markedGroup z (pair B (L.g 0) (L.g 0)) ⊆ W.markedGroup z z
  rw [L.center]

end
end ZilberPink.Coordinates.ModelConjugation.Secants
