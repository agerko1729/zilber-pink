import ZilberPink.AARClose
import ZilberPink.AARGraph
import ZilberPink.AARSelect

/-!
# Displaced horizontal representatives and Lie lifts

The representative lies on the original comparison graph.
Its base prime is computed from the projected points.
The sampled subvarieties enter only through their separation.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {Z : ℕ → Subvariety X}

/-- The displacement is measured in the original graph coordinates.
No membership of the displaced point in the sampled subvariety is imposed. -/
def HasDisplacedLie (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) : Prop :=
  ∃ v : ℕ → Vec n,
    let z := D.lift ∘ v
    let t := L.g ∘ L.q ∘ v
    (∀ᶠ a in (I : Filter ℕ), M.chart L.j (t a) = v a) ∧
    (∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) ∧ Gap I u g z ∧
    ∃ (N : Locus.MaximalSystem I u z)
      (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf t) t),
      ∀ᶠ a in (I : Filter ℕ), lie (V.germGroup (B.Y a) D.i (t a)) ⊆
        ((PrimeChart.zariskiTangent (N.prime a) (z a)).map (derivativeAt D.marking (z a)) : Set (Mat r))

private def fallback (w : Vec ν) : V.FrameChart w :=
  ⟨d,L.g,L.j,L.chart,L.plot.analytic_chart L.chart.self_of_nhds,L.immersed,D.i,L.center.symm ▸ D.mem,
   D.S,D.frame,fun _ => 0,rfl,analyticAt_const,fun _ => 1,rfl,fun _ _ => analyticAt_const⟩

private theorem shifted_charts {v : ℕ → Vec n}
    (hv : Tendsto v (I : Filter ℕ) (𝓝 (M.chart L.j x)))
    (ht : ∀ᶠ a in (I : Filter ℕ), M.chart L.j (L.g (L.q (v a))) = v a) :
    ∃ F : ∀ a, V.FrameChart (D.lift (v a)),
      ∀ᶠ a in (I : Filter ℕ), (F a).RecoversBase (Fin.castAddEmb (r*r)) L.j ∧
        ∃ (h : D.Shift (L.q (v a))) (hq : AnalyticAt ℂ L.q (v a)), F a = D.frameChart h hq := by
  classical
  let P (a) (f : V.FrameChart (D.lift (v a))) := f.RecoversBase (Fin.castAddEmb (r*r)) L.j ∧
    ∃ (h : D.Shift (L.q (v a))) (hq : AnalyticAt ℂ L.q (v a)), f = D.frameChart h hq
  have hq : Tendsto (L.q ∘ v) (I : Filter ℕ) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto.comp hv
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ f, P a f := by
    filter_upwards [hv.eventually D.eventually_recoversBase,hq.eventually L.chart,ht] with a h hj he
    obtain ⟨h,hq,hr⟩ := h ⟨L.g (L.q (v a)),Set.mem_univ _,hj,he⟩
    exact ⟨D.frameChart h hq,hr,h,hq,rfl⟩
  let F := fun a => if ha : ∃ f, P a f then ha.choose else D.fallback (D.lift (v a))
  refine ⟨F,he.mono fun a ha => ?_⟩
  change P a (F a)
  rw [show F a = ha.choose from dif_pos ha]
  exact ha.choose_spec

/-- Fields at the displaced representative before adjoining the
flag entries. The lifts and the kernel test use the same prime. -/
structure ShiftedData (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) (Z : ℕ → Subvariety X)
    (A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν)) where
  z : ℕ → Vec ν
  close : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)
  gap : Gap I u g z
  limit : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x))
  N : Locus.MaximalSystem I u z
  B : ProjectiveModel.BaseLocus (M := M) I u L.j Z y
  F : ∀ a, V.FrameChart (z a)
  recovers : ∀ᶠ a in (I : Filter ℕ), (F a).RecoversBase (Fin.castAddEmb (r*r)) L.j
  lifts : ∀ᶠ a in (I : Filter ℕ), (F a).AffineLifts N.s (N.p a) (B.Y a)
  rows : ∀ᶠ a in (I : Filter ℕ), (F a).AffineRows N.s (N.p a) (A.map (eval (z a))) (FrameTuple.baseMatrix n r)
  origin : ∀ᶠ a in (I : Filter ℕ), ∀ w,
    (F a).base ((F a).π w) = L.g (L.q (FrameTuple.base n r w)) ∧
    FrameTuple.matrix ν r (D.extendFrame w) = ((F a).θ w)⁻¹ * (F a).S ((F a).π w)

theorem exists_shiftedData (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hb : M.BaseSamples I u g L.j Z y)
    {A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν)} (hA : D.KernelRows A) (hl : D.HasDisplacedLie I u g y) :
    Nonempty (D.ShiftedData I u g y Z A) := by
  obtain ⟨v,hv,he,hg,N,T,hT⟩ := hl
  let z := D.lift ∘ v
  let t := L.g ∘ L.q ∘ v
  let j : Fin n ↪ Fin ν := Fin.castAddEmb (r*r)
  have hp (a) : z a ∘ j = v a := FrameTuple.base_pack _ _
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have ha : Tendsto (M.chart L.j ∘ y) (I : Filter ℕ) (𝓝 (M.chart L.j x)) :=
    (M.continuousAt_chart hj).tendsto.comp hy
  have hm (i) : Moderate I u g (fun a => M.chart L.j (y a) i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp ha i)
  have hc (i) : Negligible I u g (fun a => M.chart L.j (y a) i - z a (j i)) := by
    apply (he (j i)).congr
    exact .of_forall fun a => congrArg (· - z a (j i)) (congrFun (FrameTuple.base_pack _ _) i)
  have hs' : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) :=
    tendsto_of_negligible_coords hu (D.germAnalytic_graph.continuousAt.tendsto.comp hy) he
  have ht : Tendsto v (I : Filter ℕ) (𝓝 (M.chart L.j x)) :=
    tendsto_of_negligible_coords hu ha fun i => (hc i).congr
      (.of_forall fun a => congrArg (M.chart L.j (y a) i - ·) (congrFun (hp a) i))
  have hq : Tendsto (L.q ∘ v) (I : Filter ℕ) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto.comp ht
  obtain ⟨F,hF⟩ := D.shifted_charts ht hv
  have hr := hF.mono fun _ h => h.1
  have hh : ∀ᶠ a in (I : Filter ℕ), M.rep (t a) L.j ≠ 0 ∧ M.chart L.j (t a) = z a ∘ j :=
    ((hq.eventually L.chart).and hv).mono fun a h => ⟨h.1,h.2.trans (hp a).symm⟩
  have hw := ProjectiveModel.baseSamples_of_gap (y := t) j hg hh
  obtain ⟨B⟩ := hb.exists_locus hu.2
  have hy' : B.Y =ᶠ[(I : Filter ℕ)] T.Y := B.eq_of_residue T hb hw hu hM hm
    (fun i => (hc i).congr (hh.mono fun a h => congrArg (M.chart L.j (y a) i - ·) (congrFun h.2 i).symm))
  have hl : ∀ᶠ a in (I : Filter ℕ), (F a).GermLieBound N.s (N.p a) (B.Y a) := by
    apply (FrameChart.germLieBound_iff_prime N F B.Y).mpr
    filter_upwards [hF,hT,hy'] with a hF hT he
    obtain ⟨h,hq,hf⟩ := hF.2
    rw [he,hf,D.marking_eq h hq]
    rw [show (D.frameChart h hq).base 0 = L.g (L.q (v a)) from congrArg L.g (add_zero _)]
    exact hT
  have hl' := FrameChart.eventually_affineLifts j F hs hM B hb hu hg hm hc
    (hr.mono fun _ h => ⟨h.1,h.2.1⟩) N hl
  have hproj := FrameChart.eventually_recovers j B hb hu hM hm hg hc N F hr
  refine ⟨⟨z,he,hg,hs',N,B,F,hr,hl',?_,?_⟩⟩
  · filter_upwards [hF,hq.eventually hA,hv,hproj] with a hF hA hv hp
    obtain ⟨h,hq,hf⟩ := hF.2
    rw [hf] at hp ⊢
    apply hA (v a) rfl hv h hq _ _ (N.chart a)
    filter_upwards [hp] with w hw he
    rw [FrameTuple.mulVec_baseMatrix]
    exact (hw he).2
  filter_upwards [hF] with a hF w
  obtain ⟨h,hq,hf⟩ := hF.2
  rw [hf,D.marking_eq h hq]
  simp only [frameChart,extendFrame,FrameTuple.matrix_pack,add_sub_cancel,and_self]

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
