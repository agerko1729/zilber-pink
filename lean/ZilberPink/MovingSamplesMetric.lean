import ZilberPink.MovingSamplesData
import ZilberPink.PointMotionMetric
import ZilberPink.ABOGerms
import ZilberPink.ResolutionAtlas
import ZilberPink.WallPlotSource
import ZilberPink.MovingSamplesShrink

/-!
# A single transported marking for an entire inner sheet
-/

/-!
## Logarithmic depth and the Weil form in boundary markings

Moderateness and the base residue test alone suffice for
every fixed strip. A single choice of paths can be made
before choosing the subvarieties and the comparison scale.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


variable {x : X} {T : M.BoundaryChart} {S : HolomorphicSector M x T.K T.k}

def InStrip (S : HolomorphicSector M x T.K T.k) (A : ℝ) : Prop :=
  ∀ᶠ a in (I : Filter ℕ), ∃ (p : T.K) (z : Vec T.k) (γ : Path (M.point (E.y a)) (M.point x)),
    S.lift (p,z) = ⟨M.point (E.y a),.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
    (∀ i, |(z i).re| ≤ A) ∧ (frameValue E.S (E.x a)).det ≠ 0 ∧
    ∀ i, step V.label (frameValue E.S (E.x a)) i = step V.label (V.transportedFrame γ).val i

include hu in
theorem sector_of_strip (hM : M.StableOverAlgebraics) (hS : T.IsLift S)
    {A : ℝ} (h : E.InStrip S A) : ∃ m, E.InSector S m := by
  obtain ⟨R,k,hR,hT⟩ := T.strip_decay hM hS A
  obtain ⟨B,hB⟩ := exists_nat_ge (2+2*R)
  obtain ⟨c,hc⟩ := exists_nat_ge g
  have hm (i) : Moderate I u g (fun a => M.chart E.j (E.y a) i) := by
    apply (E.sample.point (E.idx i)).of_norm_le
    filter_upwards [E.coords] with a ha
    rw [ha]
    rfl
  have hb : M.BaseSamples I u c E.j Z E.y :=
    E.base.move hu hc hm E.base.mem (fun _ => by simpa only [sub_self] using negligible_zero I u g)
  have ht := hb.fixed_separation hu.2 (fun i s hs => hm i s (hc.trans_lt hs)) k
  refine ⟨c+2,?_⟩
  filter_upwards [h,ht,hu.2.eventually (eventually_ge_atTop B)] with a ha ht hu
  obtain ⟨p,z,γ,he,hz,hr,hd,hf⟩ := ha
  refine ⟨p,z,γ,he,hz,?_,hd,hf⟩
  have hh := hT p z (E.y a) (congrArg PathCover.Total.proj he) hz hr
  have hn := ht.sector_depth (by positivity) hR zero_lt_one (fun i => zero_le_one.trans (hz i)) hh
  let t : ℝ := u a
  have hbig : 2+2*R ≤ t := hB.trans (Nat.cast_le.mpr hu)
  have ht' : 1 ≤ t := by linarith only [hbig,hR]
  change ‖z‖ ≤ R + (t^(c+1)+R)/1 at hn
  change 1+‖z‖ ≤ t^(c+2)
  calc
    _ ≤ 1+2*R + t^(c+1) := by linarith only [hn]
    _ ≤ (1+2*R)*t^(c+1) + t^(c+1) := add_le_add_left
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht')) _
    _ = t^(c+1)*(2+2*R) := by ring
    _ ≤ t^(c+1)*t := mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = _ := (pow_succ t (c+1)).symm

include hu in
theorem markedMetric_of_strip (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hS : T.IsLift S)
    {A : ℝ} (h : E.InStrip S A) : ∃ m, E.MarkedMetric x m := by
  obtain ⟨m,hm⟩ := E.sector_of_strip hu hM hS h
  exact E.markedMetric_of_sector hu hs hm

end SectorJetData

theorem exists_jet_markings (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X) :
    ∃ γ : ∀ y, Path (M.point y) (M.point x),
      ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (Z : ℕ → Subvariety X) (E : V.SectorJetData I u g Z),
        0 ≤ g → Tendsto u (I : Filter ℕ) atTop →
        (∀ᶠ a in (I : Filter ℕ), (frameValue E.S (E.x a)).det ≠ 0 ∧
          ∀ i, step V.label (frameValue E.S (E.x a)) i = step V.label (V.transportedFrame (γ (E.y a))).val i) →
        ∃ m, E.MarkedMetric x m := by
  classical
  obtain ⟨C,hC⟩ := M.hasBoundaryAtlas
  choose S hS using fun D : C => D.val.exists_lift hs x
  have he (y : X) : ∃ (γ : Path (M.point y) (M.point x)) (D : C) (p : D.val.K) (z : Vec D.val.k),
      (S D).lift (p,z) = ⟨M.point y,.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧ ∀ i, |(z i).re| ≤ Real.pi := by
    obtain ⟨D,hD,hy⟩ := hC y
    obtain ⟨p,z,γ,hγ,hz,hr,_⟩ := D.covered_lift (hS ⟨D,hD⟩) hy
    exact ⟨γ,⟨D,hD⟩,p,z,hγ,hz,hr⟩
  choose γ hγ using he
  refine ⟨γ,fun I u g Z E hg hu hf => ?_⟩
  obtain ⟨D,hD⟩ := Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (f := (I : Filter ℕ)) fun a => hγ (E.y a))
  refine E.markedMetric_of_strip ⟨hg,hu⟩ hs hM (hS D) (A := Real.pi) ?_
  filter_upwards [hf,hD] with a hf hD
  obtain ⟨p,z,he,hz,hr⟩ := hD
  exact ⟨p,z,γ _,he,hz,hr,hf⟩

end
end ZilberPink.Coordinates.Variation

/-!
## Horizontal lifts on moving balls with a prescribed central marking
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

open Set PathCover Metric WeightEstimate

theorem exists_marked_ball (hs : M.Smooth) {d : ℕ} {c : Vec d} {R : ℝ} (hR : 0 < R)
    {f : Vec d → X} (hf : ∀ z ∈ ball c R, M.AnalyticSource f z)
    {x y : X} (γ : Path (M.point y) (M.point x)) (hy : f c = y) :
    ∃ H : Vec d → Mat r, H c = (V.transportedFrame γ).val ∧
      ∀ z ∈ ball c R, MarkedSource V.weight V.label (V.Q x) H z ∧
        ∃ δ : Path (M.point (f z)) (M.point x), (V.transportedFrame δ).val = H z := by
  classical
  subst y
  let U := ball c R
  have h₀ : c ∈ U := mem_ball_self hR
  let b : U := ⟨c,h₀⟩
  let q : Total (M.point x) := ⟨M.point (f c),.mk γ.symm⟩
  letI : ContractibleSpace U := (convex_ball _ _).contractibleSpace ⟨c,h₀⟩
  letI : LocPathConnectedSpace U := isOpen_ball.locPathConnectedSpace
  have hc : ContinuousOn (M.point ∘ f) U := fun z hz =>
    (ProjectiveModel.AnalyticSource.continuousAt (hf z hz)).continuousWithinAt
  let F : C(U,M.Points) := ⟨U.restrict (M.point ∘ f),continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨G,⟨hG,he⟩,_⟩ := (TraceBound.base_covering hs _).existsUnique_continuousMap_lifts F b q rfl
  let L := fun z => if hz : z ∈ U then G ⟨z,hz⟩ else q
  have hl (z : Vec d) (hz : z ∈ U) : L z = G ⟨z,hz⟩ := dif_pos hz
  have hL : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_restrict,show U.restrict L = G from funext fun z => hl z z.2]
    exact G.continuous
  let A := fun z => V.backChange (L z)
  have hA : A c = V.transportChange γ := by
    change V.backChange (L c) = _
    rw [show L c = q from (hl c h₀).trans hG,backChange]
    change (V.arcChange (Homeomorph.refl M.Points) (.mk γ.symm))⁻¹ = _
    rw [arcChange_mk]
    change (V.transportChange γ.symm)⁻¹ = _
    rw [transportChange_symm,inv_inv]
  let H := fun z => (A z).l * V.H (f z) (f z)
  refine ⟨H,by unfold H; rw [hA]; rfl,fun z hz => ?_⟩
  have hproj (z) (hz : z ∈ U) : (L z).proj = M.point (f z) := (congrArg Total.proj (hl z hz)).trans (congrFun he _)
  have hw : ∃ δ : Path (M.point (f z)) (M.point x), V.transportChange δ = A z := by
    rw [← hproj z hz]
    exact V.backChange_reached (L z)
  obtain ⟨δ,hδ⟩ := hw
  have he : (V.transportedFrame δ).val = H z := congrArg (fun e : RationalChange r => e.l * V.H (f z) (f z)) hδ
  have ht : ∀ᶠ t in 𝓝 z, ∃ h : f t ∈ V.patch (f z), A t = A z * V.transition h (V.covers (f t)) := by
    filter_upwards [(hL.continuousAt (isOpen_ball.mem_nhds hz)).eventually (V.backChange_near (L z)),
      isOpen_ball.eventually_mem hz] with t ht hh
    simpa only [hproj t hh,hproj z hz,M.value_point] using ht
  refine ⟨⟨he ▸ V.polarized_transportedFrame δ,?_⟩,δ,he⟩
  intro m p hp h₀
  have hplot : M.Plot (fun s => (f ∘ p) (0+s)) := by simpa only [zero_add] using hf z hz p hp h₀
  have ht' : Tendsto p (𝓝 0) (𝓝 z) := h₀ ▸ hp.continuousAt.tendsto
  subst z
  have hh := V.markedAt_of_local_transport (A ∘ p) (f := f ∘ p) (t := 0) hplot δ hδ (ht'.eventually ht)
  simpa only [Function.comp_def,zero_add,H] using hh.2

end
end ZilberPink.Coordinates.Variation

/-!
## Polynomial metric bounds at moderate separated centers
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel

theorem exists_base_diagonal (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hb : M.BaseSamples I u g j Z b)
    (hm : ∀ i, Moderate I u g (fun a => M.chart j (b a) i)) :
    ∃ d : ℕ, ∀ᶠ a in (I : Filter ℕ), ∃ γ : Path (M.point (b a)) (M.point x),
      ∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^d := by
  classical
  obtain ⟨U,hU⟩ := M.hasBoundaryAtlas
  have hy : ∀ᶠ a in (I : Filter ℕ), ∃ D : U, b a ∈ D.val.covered := .of_forall fun a => by
    obtain ⟨D,hD,h⟩ := hU (b a)
    exact ⟨⟨D,hD⟩,h⟩
  obtain ⟨D,hy⟩ := Ultrafilter.eventually_exists_iff.mp hy
  obtain ⟨S,R,k,hR,hS⟩ := D.val.exists_sector hs hM x
  obtain ⟨C,N,_,hc⟩ := V.sector_diagonal hs S
  obtain ⟨B,hB⟩ := exists_nat_ge (2+2*R)
  obtain ⟨c,hg⟩ := exists_nat_ge g
  have hv : M.BaseSamples I u c j Z b :=
    hb.move hu hg hm hb.mem (fun _ => by simpa only [sub_self] using negligible_zero I u g)
  have ht := hv.fixed_separation hu.2 (fun i s hs => hm i s (hg.trans_lt hs)) k
  refine ⟨(c+2)*N+1,?_⟩
  filter_upwards [hy,ht,hu.2.eventually (eventually_ge_atTop B),hu.2.eventually (eventually_ge_atTop C)] with a hy ht hh hu
  obtain ⟨p,z,γ,he,hz,hr⟩ := hS (b a) hy
  have hn := ht.sector_depth (by positivity) hR zero_lt_one (fun i => zero_le_one.trans (hz i)) (hr _ le_rfl)
  let t : ℝ := u a
  have hbig : 2+2*R ≤ t := hB.trans (Nat.cast_le.mpr hh)
  have ht' : 1 ≤ t := by linarith only [hbig,hR]
  change ‖z‖ ≤ R + (t^(c+1)+R)/1 at hn
  have hr' : 1+‖z‖ ≤ t^(c+2) := by
    calc
      _ ≤ 1+2*R + t^(c+1) := by linarith only [hn]
      _ ≤ (1+2*R)*t^(c+1) + t^(c+1) := add_le_add_left
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht')) _
      _ = t^(c+1)*(2+2*R) := by ring
      _ ≤ t^(c+1)*t := mul_le_mul_of_nonneg_left hbig (by positivity)
      _ = _ := (pow_succ t (c+1)).symm
  refine ⟨γ,fun i => ?_⟩
  rw [pow_succ,pow_mul,mul_comm]
  exact (hc _ _ hz _ _ he i).trans (mul_le_mul (Nat.cast_le.mpr hu)
    (pow_le_pow_left₀ (by positivity) hr' _) (by positivity) (Nat.cast_nonneg _))

end
end ZilberPink.Coordinates.Variation

/-! ## The marking on the inner sheet -/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

open Metric Set WeightEstimate

structure WindowMarking (V : Variation M r) (x : X) (W : M.SampleWindow I u κ j Z b) where
  H : ℕ → Vec W.dim → Mat r
  m : ℕ
  spec : ∀ᶠ a in (I : Filter ℕ), (∀ t ∈ W.region a, MarkedSource V.weight V.label (V.Q x) (H a) t ∧
    ∃ γ : Path (M.point (W.f a t)) (M.point x), (V.transportedFrame γ).val = H a t) ∧
      ∀ i, (weilForm V.weight V.label (V.Q x) (H a (W.center a)) i i).re ≤ (u a:ℝ)^m

theorem exists_windowMarking (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hb : M.BaseSamples I u g j Z b)
    (hm : ∀ i, Moderate I u g (fun a => M.chart j (b a) i)) (W : M.SampleWindow I u κ j Z b) :
    Nonempty (V.WindowMarking x W) := by
  classical
  obtain ⟨m,h⟩ := V.exists_base_diagonal hs hM x hu hb hm
  let P := fun a (H : Vec W.dim → Mat r) =>
    (∀ t ∈ W.region a, MarkedSource V.weight V.label (V.Q x) H t ∧
      ∃ γ : Path (M.point (W.f a t)) (M.point x), (V.transportedFrame γ).val = H t) ∧
      ∀ i, (weilForm V.weight V.label (V.Q x) (H (W.center a)) i i).re ≤ (u a:ℝ)^m
  have ht : ∀ᶠ a in (I : Filter ℕ), ∃ H, P a H := by
    filter_upwards [W.spec,h] with a hw h
    obtain ⟨γ,hγ⟩ := h
    have ha : ∀ t ∈ W.region a, M.AnalyticSource (W.f a) t := by
      intro t ht d q hq h₀
      have he : Tendsto q (𝓝 0) (𝓝 t) := h₀ ▸ hq.continuousAt.tendsto
      refine ⟨j,(he.eventually (isOpen_ball.eventually_mem ht)).mono fun z hz => (hw.2.1 _ hz).1,?_⟩
      exact (hw.2.1 _ ht).2.1.comp_of_eq hq h₀
    obtain ⟨H,hH,h⟩ := V.exists_marked_ball (c := W.center a) hs (show 0 < fineRadius u κ a from Real.exp_pos _) ha γ hw.1
    exact ⟨H,h,fun i => by rw [hH]; exact hγ i⟩
  let H := fun a => if h : ∃ H, P a H then h.choose else fun _ => 1
  exact ⟨⟨H,m,ht.mono fun a h => by change P a (H a); simpa only [H,dif_pos h] using h.choose_spec⟩⟩

private theorem exists_line {d : ℕ} {c w : Vec d} {s R : ℝ} (hs : 0 < s) (hd : dist w c < s*R) :
    ∃ p : ℂ → Vec d, p 0 = c ∧ p s = w ∧ AnalyticOnNhd ℂ p univ ∧ MapsTo p (ball 0 1) (ball c R) := by
  let v := w - c
  let p := fun z : ℂ => c + (z / (s:ℂ)) • v
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨p,by simp [p],by simp [p,v,hs'],fun z _ => ?_,fun z hz => ?_⟩
  · exact analyticAt_const.fun_add ((analyticAt_id.div analyticAt_const hs').smul analyticAt_const)
  rw [mem_ball,dist_eq_norm,show p z - c = (z / (s:ℂ)) • v from add_sub_cancel_left ..,
    norm_smul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_mul_eq_mul_div,div_lt_iff₀ hs,mul_comm R]
  rw [mem_ball,dist_zero_right] at hz
  rw [dist_eq_norm] at hd
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt hd

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b} (T : V.WindowMarking x W)

omit [IrreducibleSpace X] in
theorem WindowMarking.inner (hu : Tendsto u (I : Filter ℕ) atTop) (hk : 0 < κ) (hg : κ < g) :
    ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ (W.shrink hu hk hg).region a, t ∈ W.region a ∧
      ∀ i, (weilForm V.weight V.label (V.Q x) (T.H a t) i i).re ≤ (u a:ℝ)^(T.m+1) := by
  obtain ⟨s,hs,h₁,h⟩ := DiskMetric.exists_diagonal_disk V.weight V.label
  filter_upwards [T.spec,hu.eventually (eventually_ge_atTop 2),
    fineRadius_le hu (hk.trans hg) 1 s⁻¹,Sampling.sampleRadius_lt_fineRadius hu hk hg] with a hT hu' hf hh t ht
  rw [neg_one_mul] at hf
  have hl := hf.trans_lt hh
  have hn : fineRadius u g a < s * fineRadius u κ a := by
    rw [inv_mul_lt_iff₀ hs] at hl
    exact hl
  have ht' : dist t (W.center a) < s * fineRadius u κ a := (mem_ball.mp ht).trans hn
  obtain ⟨p,h₀,hp,ha,hp'⟩ := exists_line hs ht'
  have hmem : (s:ℂ) ∈ ball 0 1 := by simpa [abs_of_pos hs] using (show s < 1 by linarith only [h₁])
  refine ⟨hp ▸ hp' hmem,fun i => ?_⟩
  have hm := h (V.Q x) (T.H a ∘ p) (fun z hz => (hT.1 _ (hp' hz)).1.curve (ha z (mem_univ _)))
    (s:ℂ) (by simp [abs_of_pos hs]) i
  rw [Function.comp_apply,Function.comp_apply,hp,h₀] at hm
  rw [pow_succ,mul_comm]
  exact hm.trans ((mul_le_mul_of_nonneg_left (hT.2 i) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (5:ℝ)/4 ≤ 2) (by exact_mod_cast hu')) (by positivity)))

end
end ZilberPink.Coordinates.Variation
