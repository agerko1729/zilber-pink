import ZilberPink.RationalJetLocus
import ZilberPink.ABFComponent
import ZilberPink.AARRational
import ZilberPink.LowFlagSystems

/-!
# Flag equations at an arbitrary comparison representative

The flags on the chart can be tested before performing
any correction to land on the horizontal graph.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

def residueFlag (w : Vec ν) : Mat r := FrameTuple.matrix ν r (D.extendFrame w)

theorem residueFlag_eq (w : Vec ν) :
    D.residueFlag w = (D.marking w)⁻¹ * D.S (parameter (L := L) w) :=
  FrameTuple.matrix_pack _ _

theorem analytic_residueFlag : AnalyticAt ℂ D.residueFlag (D.graph x) :=
  analyticAt_matrix fun i j => (FrameTuple.analytic_matrix ν r _ i j).comp D.extendFrame_analytic

theorem det_residueFlag_ne : (D.residueFlag (D.graph x)).det ≠ 0 := D.near_flagGraph.self.2.1

namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))

def chartFlag (a : ℕ) := D.residueFlag ∘ (P.N.chart a).c

@[simp] theorem chartFlag_zero (a : ℕ) : P.chartFlag a 0 = D.residueFlag (z a) := by
  simp only [chartFlag,Function.comp_apply,(P.N.chart a).center]

include hu hy in
theorem chartFlag_limit : Tendsto (fun a => P.chartFlag a 0) (I : Filter ℕ) (𝓝 (D.residueFlag (D.graph x))) := by
  simp only [chartFlag_zero]
  exact D.analytic_residueFlag.continuousAt.tendsto.comp (P.limit hu hy)

include hM hu hy in
theorem flagGraph_locus {E : ℕ → Finset (JetRing (ν+r*r))} (hE : LowHeightList I u E)
    (he : ∀ᶠ a in (I : Filter ℕ), ∀ q ∈ E a, eval (D.flagGraph (y a)) q = 0) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 0, ∀ q ∈ E a, eval (D.extendFrame ((P.N.chart a).c t)) q = 0 := by
  have hv := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  have hz := P.limit hu hy
  have ht := D.extendFrame_analytic
  obtain ⟨A,B,hA,hB,h⟩ := D.rational_frame
  have hr : ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (P.N.prime a) →
      ∀ k, eval w (A k) ≠ 0 ∧ eval w (A k) * D.extendFrame w k = eval w (B k) := by
    filter_upwards [hz.eventually h.eventually_nhds,D.projection_into_component hM hu hy P.close P.gap P.N P.B]
      with a h h'
    filter_upwards [h,h'] with w h h' hw
    exact h (h' hw).1
  have hval := hE.on_rational_locus (z := D.extendFrame ∘ z) (x := D.flagGraph ∘ y) P.N (Fin.castAddEmb (r*r))
    (fun a => D.base_extendFrame _) P.gap hu
    (fun i => Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp (ht.continuousAt.tendsto.comp hv) i))
    (fun i => Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp (ht.continuousAt.tendsto.comp hz) i))
    (negligible_analytic_coords hu hv P.close ht) A B hA hB
    (hr.mono fun a h => h.self_of_nhds (P.N.chart a).center_mem) he
  filter_upwards [hr,hval,P.N.system.zero] with a hr hval h₀
  let C := P.N.chart a
  have hc : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by
    simpa only [C.center] using C.analytic.continuousAt.tendsto
  filter_upwards [hc.eventually hr,hc.eventually hval,C.eventually_locus h₀] with t hr hval ht
  exact hval ht _ (hr ht)

include hM hu hy in
theorem chartFlag_tests {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
    (hB : ∀ a, Polarized V.weight V.label (Q a) (B a)) (b : ℕ → ℤ)
    (ht : ∀ᶠ a in (I : Filter ℕ), pointBasisHeight V.weight V.label (B a) ≤ u a)
    (hr : ∀ᶠ a in (I : Filter ℕ), Filtered.rank (parabolicSpace V.label (B a))
      (lieSpace (rational_pointGroup V.weight V.label (B a) (hB a).basis)) ≤ b a)
    (hx : ∀ᶠ a in (I : Filter ℕ), D.residueFlag (D.graph (y a)) ∈
      arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (B a)) (B a))) :
    ∃ F : ∀ a, FlagSystem (hB a) (b a), ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 0,
      (P.chartFlag a t).det ≠ 0 ∧
      (∀ s, Tensor.weight V.weight V.label s < 0 → (rho (F a).D.m (F a).D.k (P.chartFlag a t)⁻¹).mulVec (F a).D.v s = 0) ∧
      Filtered.rank (parabolicSpace V.label (P.chartFlag a t))
        (lieSpace (rational_pointGroup V.weight V.label (B a) (hB a).basis)) ≤ b a := by
  obtain ⟨F,hF⟩ := low_flagSystems V.weight V.label hB b hu.2 ht
  let S := flagVariables n r
  have hzero : ∀ᶠ a in (I : Filter ℕ), ∀ q ∈ (F a).pullback S, eval (D.flagGraph (y a)) q = 0 := by
    filter_upwards [hr,hx] with a hr hx
    apply ((F a).eval_pullback S _).mpr
    rw [frameValue_flagVariables]
    exact (F a).vanishes hr hx
  have hd := (continuous_id.matrix_det.continuousAt.comp D.analytic_residueFlag.continuousAt).eventually_ne D.det_residueFlag_ne
  refine ⟨F,?_⟩
  filter_upwards [P.flagGraph_locus hM hu hy (hF _ S) hzero,(P.limit hu hy).eventually hd.eventually_nhds] with a h hd
  let C := P.N.chart a
  have hc : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by
    simpa only [C.center] using C.analytic.continuousAt.tendsto
  filter_upwards [h,hc.eventually hd] with t h hd
  refine ⟨hd,((F a).test _ hd).mpr ?_⟩
  have ht := ((F a).eval_pullback S _).mp h
  rw [frameValue_flagVariables] at ht
  exact ht

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
