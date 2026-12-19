import ZilberPink.MovingPicardWindow
import ZilberPink.MovingPicardFlag
import ZilberPink.MovingSamplesLinear

/-!
# A local linear comparison at moving centers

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
