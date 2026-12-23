import ZilberPink.MovingPicardWindow
import ZilberPink.MovingSamplesMetric
import ZilberPink.AdherenceChart
import ZilberPink.MovingSamplesLinear

/-!
# Passing from an arithmetic germ to the bounded comparison graph
-/

/-!
## Conditional order test on an actual moving sheet

All velocities and the nearby affine prime can be chosen
after the sheet. Agreement with its transported marking
is required only on points of the sampled member.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b}

def WindowMarking.shrink (T : V.WindowMarking x W)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hk : 0 < κ) (hg : κ < g) :
    V.WindowMarking x (W.shrink hu hk hg) where
  H := T.H
  m := T.m
  spec := by
    filter_upwards [T.spec,T.inner hu hk hg] with a ht hs
    exact ⟨fun t h => ht.1 _ (hs _ h).1,ht.2⟩

namespace WindowGraph

variable (H : V.WindowGraph W) (T : V.WindowMarking x W) {d : ℕ}

def Agrees : Prop :=
  ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ W.region a, W.f a t ∈ (Z a : Set X) →
    (frameValue H.S (H.G a t)).det ≠ 0 ∧ ∀ p, step V.label (frameValue H.S (H.G a t)) p = step V.label (T.H a t) p

omit [IrreducibleSpace X] in
theorem markedMetric (hk : 0 < κ) (hg : κ < g) (ha : H.Agrees T)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d)
    (D : H.Velocities g d) (R : D.Representative) : (H.data hu hd D R).MarkedMetric x (T.m+1) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hg
  let F := W.shrink hu.2 hk hs
  filter_upwards [D.germ,D.base.mem,T.spec,T.inner hu.2 hk hs,ha,Sampling.sampleRadius_lt_fineRadius hu.2 (hk.trans hs) hs']
    with a hD hy hT hi ha hh
  let t := M.chart j (D.y a) ∘ W.π
  have h₀ : W.f a t = D.y a := hD.2.1
  have ht : t ∈ F.region a := F.mem_region (hD.2.2.1.trans_lt hh)
  have hc := (hT.1 t hD.1).2
  rw [h₀] at hc
  obtain ⟨γ,hγ⟩ := hc
  change ∃ γ : Path (M.point (D.y a)) (M.point x),
    (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^(T.m+1)) ∧
    (frameValue H.S (H.G a t)).det ≠ 0 ∧ ∀ p, step V.label (frameValue H.S (H.G a t)) p = step V.label (V.transportedFrame γ).val p
  refine ⟨γ,?_⟩
  rw [hγ]
  exact ⟨(hi _ ht).2,ha _ hD.1 (h₀.symm ▸ hy.1)⟩

def OrderTest (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d) : Prop :=
  ∀ D : H.Velocities g d, ∃ R : D.Representative, (H.data hu hd D R).Tested

theorem displaced {c k : ℕ} (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hcost : ∀ a, M.chartCost (Z a) ≤ u a) (hupper : ∀ᶠ a in (I : Filter ℕ), u a ≤ (M.chartCost (Z a))^k)
    (hb : M.BaseSamples I u c j Z b) (hM : M.StableOverAlgebraics) (hm : ∀ i, Moderate I u c (fun a => M.chart j (b a) i))
    (hk : c < κ) (hg : κ < g) (hc : ((5*(2+H.m):ℕ):ℝ) ≤ g) (he : ((H.e+1:ℕ):ℝ) ≤ g)
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d)
    (ha : H.Agrees T) (hj : H.OrderTest hu hd) : V.HasDisplacedJets I Z c b := by
  have h₀ : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
  obtain ⟨D,hD⟩ := H.exists_samples hb hM ⟨h₀,hu.2⟩ hm hk hg hc he hd
  obtain ⟨R,hR⟩ := hj D
  refine ⟨u,g,k,hu.1,hcost,hupper,H.data hu hd D R,hR,⟨x,T.m+1,H.markedMetric T (h₀.trans_lt hk) hg ha hu hd D R⟩,
    hb.mem.mono fun _ h => h.2,fun i => ?_⟩
  obtain ⟨s,hs,h⟩ := hD i
  refine ⟨s,hs,h.mono fun a h => h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))⟩
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hcost a)) (h₀.trans hs.le)

end WindowGraph
end
end ZilberPink.Coordinates.Variation

/-!
## Continuation of agreement with the transported flag

A polynomial multiple of the frame determinant may be any
nowhere-vanishing analytic scalar. This retains the
nonvanishing condition when the frame is written by clearing
denominators.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Set ComplexGerms MvPolynomial Tensor
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r d m : ℕ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {w : ℤ}
    {H F : Vec d → Mat r} {G : Vec d → Vec m} {x : Vec d} {U : Set (Vec d)}

theorem continues_flag (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (hH : ∀ t ∈ U, MarkedSource w a Q H t) (hF : ∀ i j, AnalyticOnNhd ℂ (fun t => F t i j) U)
    (hd : ∀ t ∈ U, (F t).det ≠ 0) (hg : ∀ᶠ t in 𝓝 x, ∀ p, step a (F t) p = step a (H t) p) :
    ∀ t ∈ U, ∀ p, step a (F t) p = step a (H t) p := by
  let T := {t | ∀ p, step a (F t) p = step a (H t) p}
  have hT (y) (hy : y ∈ U) : ZerosAt T y := by
    obtain ⟨B,hB,h⟩ := (hH y hy).frame
    have ha := analyticAt_flagMatch a (fun i j => hF i j y hy)
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB i) j)
    apply (ZerosAt.iInter (fun i => ZerosAt.zero (analyticAt_pi_iff.mp ha i))).congr
    filter_upwards [h,ho.eventually_mem hy] with z hz hm
    change _ ↔ ∀ p, step a (F z) p = step a (H z) p
    simp only [mem_iInter,mem_setOf_eq,← hz.2,← flagMatch_eq_zero a (hd z hm) hz.1,funext_iff,Pi.zero_apply]
  exact (AttachedChart.propagate hc hT hx hg).trans interior_subset

theorem continues_frame (S : Fin r × Fin r → MvPolynomial (Fin m) ℤ)
    (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (hH : ∀ t ∈ U, MarkedSource w a Q H t) (hG : AnalyticOnNhd ℂ G U)
    (p : MvPolynomial (Fin m) ℂ) (q : Vec d → ℂ) (hq : AnalyticOnNhd ℂ q U) (hn : ∀ t ∈ U, q t ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, (frameValue S (G t)).det * eval (G t) p = q t ∧
      ∀ i, step a (frameValue S (G t)) i = step a (H t) i) :
    ∀ t ∈ U, (frameValue S (G t)).det ≠ 0 ∧ ∀ i, step a (frameValue S (G t)) i = step a (H t) i := by
  let F := frameValue S ∘ G
  have ha (p : MvPolynomial (Fin m) ℂ) : AnalyticOnNhd ℂ (fun t => eval (G t) p) U := fun t ht =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hG t ht)) p
  have hF (i j) : AnalyticOnNhd ℂ (fun t => F t i j) U := by
    simpa only [eval_map,F,Function.comp_apply,frameValue] using ha (map (Int.castRingHom ℂ) (S (i,j)))
  have hf : AnalyticOnNhd ℂ (fun t => (F t).det * eval (G t) p) U := by
    intro t ht
    apply AnalyticAt.mul _ (ha _ _ ht)
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun i _ => hF _ _ _ ht
  have hd (t) (ht : t ∈ U) : (F t).det ≠ 0 := by
    have h := hf.eqOn_of_preconnected_of_eventuallyEq hq hc hx (he.mono fun _ h => h.1) ht
    intro h'
    apply hn t ht
    change (F t).det * eval (G t) p = q t at h
    rw [h',zero_mul] at h
    exact h.symm
  exact fun t ht => ⟨hd t ht,continues_flag ho hc hx hH hF hd (he.mono fun _ h => h.2) t ht⟩

end
end ZilberPink.Coordinates.WeightEstimate

/-!
## A local linear comparison at moving centers

The determinant can be certified by a polynomial in the
graph coordinates and a surviving low test on the base.
No height constraint is imposed on that graph polynomial.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b} {T : V.WindowMarking x W} {h : ℝ}

structure WindowGerm (T : V.WindowMarking x W) where
  m : ℕ
  e : ℕ
  D : W.AffineSystem m
  idx : Fin n ↪ Fin m
  S : Fin r × Fin r → MvPolynomial (Fin m) ℤ
  G : ℕ → Vec W.dim → Vec m
  solves : D.SolvesNear G
  size : ∀ᶠ a in (I : Filter ℕ), ‖G a (W.center a)‖ ≤ Sampling.graphBound (u a) e
  p : ℕ → JetRing m
  q : ℕ → JetRing n
  low : LowHeight I u q
  survives : ∀ᶠ a in (I : Filter ℕ), q a ∉ M.chartIdeal j (Z a : Set X)
  germ : ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 (W.center a),
    G a t ∘ idx = M.chart j (W.f a t) ∧
    (frameValue S (G a t)).det * eval (G a t) (p a) = eval (M.chart j (W.f a t)) (q a) ∧
    ∀ i, step V.label (frameValue S (G a t)) i = step V.label (T.H a t) i

namespace WindowGerm

variable (L : WindowGerm T) (hb : M.BaseSamples I u h j Z b)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ i, Moderate I u h (fun a => M.chart j (b a) i)) (hk : h < κ) (hg : κ < g)

include hb hu hm hk in
omit [IrreducibleSpace X] in
theorem nonzero : ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ W.region a, eval (M.chart j (W.f a t)) (L.q a) ≠ 0 := by
  let D : W.AffineSystem L.m := { L.D with q := L.q, low_q := L.low, survives := L.survives }
  exact (D.estimates hb hu hm hk).mono fun _ h t ht => (h t ht).1

include hb hm in
omit [IrreducibleSpace X] in
theorem agreement {F : ℕ → Vec W.dim → Vec L.m}
    (he : ∀ᶠ a in (I : Filter ℕ), F a =ᶠ[𝓝 (W.center a)] L.G a)
    (hF : (L.D.shrink hu.2 (hu.1.trans_lt hk) hg).Solves F) :
    ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ (W.shrink hu.2 (hu.1.trans_lt hk) hg).region a,
      F a t ∘ L.idx = M.chart j (W.f a t) ∧
        (frameValue L.S (F a t)).det ≠ 0 ∧ ∀ i, step V.label (frameValue L.S (F a t)) i = step V.label (T.H a t) i := by
  filter_upwards [he,hF,W.spec,T.spec,T.inner hu.2 (hu.1.trans_lt hk) hg,L.nonzero hb hu hm hk,L.germ]
    with a he hf hw ht hi hq he'
  let U := Metric.ball (W.center a) (fineRadius u g a)
  have hc : W.center a ∈ U := Metric.mem_ball_self (Real.exp_pos _)
  have hu' : U ⊆ W.region a := fun _ h => (hi _ h).1
  have ha : AnalyticOnNhd ℂ (F a) U := fun t h => (hf _ h).1
  have hb : AnalyticOnNhd ℂ (M.chart j ∘ W.f a) U := fun t h => (hw.2.1 _ (hu' h)).2.1
  have hp : AnalyticOnNhd ℂ (fun t => F a t ∘ L.idx) U := fun t h =>
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (ha _ h) (L.idx i)
  have he'' := he.and he'
  have hc' : IsPreconnected U := (convex_ball _ _).isPreconnected
  have eq := hp.eqOn_of_preconnected_of_eventuallyEq hb hc' hc (he''.mono fun t h => by
    change F a t ∘ L.idx = M.chart j (W.f a t)
    rw [h.1,h.2.1])
  let q := fun t => eval (M.chart j (W.f a t)) (L.q a)
  have hq' : AnalyticOnNhd ℂ q U := fun t h => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hb _ h)) _
  have h := WeightEstimate.continues_frame L.S Metric.isOpen_ball hc' hc (fun t h => (ht.1 t (hu' h)).1)
    ha (L.p a) q hq' (fun t h => hq t (hu' h)) (he''.mono fun t h => h.1.symm ▸ h.2.2)
  exact fun t hv => ⟨eq hv,h t hv⟩

end WindowGerm
end
end ZilberPink.Coordinates.Variation

/-! ## The bounded comparison graph -/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b} {T : V.WindowMarking x W} {h : ℝ}

namespace WindowGerm

variable (L : WindowGerm T) (hb : M.BaseSamples I u h j Z b)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ i, Moderate I u h (fun a => M.chart j (b a) i)) (hk : h < κ) (hg : κ < g)
    {s : ℝ} (hs : g < s)

def extension : ℕ → Vec W.dim → Vec L.m := (L.D.exists_extension hb hu hm hk hg L.solves).choose

omit [IrreducibleSpace X] in
theorem solves_extension :
    (∀ᶠ a in (I : Filter ℕ), L.extension hb hu hm hk hg a =ᶠ[𝓝 (W.center a)] L.G a) ∧
      (L.D.shrink hu.2 (hu.1.trans_lt hk) hg).Solves (L.extension hb hu hm hk hg) :=
  (L.D.exists_extension hb hu hm hk hg L.solves).choose_spec

def graph : V.WindowGraph ((W.shrink hu.2 (hu.1.trans_lt hk) hg).shrink hu.2 ((hu.1.trans_lt hk).trans hg) hs) := by
  let F := L.extension hb hu hm hk hg
  have hF := L.solves_extension hb hu hm hk hg
  refine V.linearWindow (e := L.e) hb hu hm (hk.trans hg) hs (L.D.shrink hu.2 (hu.1.trans_lt hk) hg)
    L.idx L.S F hF.2 ?_ ?_
  · exact (L.agreement hb hu hm hk hg hF.1 hF.2).mono fun _ h t ht => (h _ ht).1
  filter_upwards [L.size,hF.1] with a ha he
  change ‖L.extension hb hu hm hk hg a (W.center a)‖ ≤ _
  rw [he.self_of_nhds]
  exact ha

omit [IrreducibleSpace X] in
theorem agrees_graph :
    (L.graph hb hu hm hk hg hs).Agrees
      ((T.shrink hu.2 (hu.1.trans_lt hk) hg).shrink hu.2 ((hu.1.trans_lt hk).trans hg) hs) := by
  let T' := T.shrink hu.2 (hu.1.trans_lt hk) hg
  have hF := L.solves_extension hb hu hm hk hg
  have ha := L.agreement hb hu hm hk hg hF.1 hF.2
  filter_upwards [ha,T'.inner hu.2 ((hu.1.trans_lt hk).trans hg) hs] with a ha ht t h _
  exact (ha _ (ht t h).1).2

end WindowGerm
end
end ZilberPink.Coordinates.Variation
