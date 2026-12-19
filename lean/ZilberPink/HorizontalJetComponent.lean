import ZilberPink.RationalJetDomain
import ZilberPink.HorizontalJetOrbit

/-!
# Comparing the two flags over a low base component
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


def chartBase (a : ℕ) := b ∘ (P.N.chart a).c

def chartCoordinates (a : ℕ) := π ∘ (P.N.chart a).c

theorem chartBase_zero (a : ℕ) : P.chartBase a 0 = b (z a) := congrArg _ (P.N.chart a).center

include P hu hy in
theorem basePoint_limit : Tendsto (M.point ∘ b ∘ z) (I : Filter ℕ) (𝓝 (M.point x)) := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  have h := L.plot.continuousAt_point.tendsto.comp ht
  rw [Function.comp_apply,L.center] at h
  exact h

include hM hu hy in
theorem rank_at_chartFlag (hs : M.Smooth) :
    ∀ᶠ a in (I : Filter ℕ), ∃ hG : RationalGroup (P.jetGroup a),
      Module.finrank ℂ (lieSpace hG) = V.data.g (P.B.Y a) ∧
      V.data.a (P.B.Y a) ≤ Filtered.rank (parabolicSpace V.label (P.chartFlag a 0)) (lieSpace hG) := by
  have ht := P.basePoint_limit hu hy
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  have hf := D.near_flagGraph.self
  have h := (ht.prodMk_nhds (P.chartFlag_limit hu hy)).eventually
    (V.eventually_rank_le_nearby hs D.mem hf.2.1 hf.2.2)
  filter_upwards [P.B.immersedPlot hp hu.2 hM,(V.openPatch _ _ D.mem).eventually_of_tendsto ht,h]
    with a hP hi hr
  obtain ⟨B⟩ := hP
  obtain ⟨t,_,ht,hG,hg,hd,_,hR⟩ := V.germGroup_maximal hs B.toLocalPlot hi
  change P.jetGroup a = V.markedGroup D.i t at hG
  rw [hG]
  refine ⟨V.markedGroup_rational ht,(V.chart_finrank ht).symm.trans hd,hR.ge.trans ?_⟩
  exact hr _ _ ((torus_le_pointGroup _ _ _).trans (hg.self (B.center ▸ B.lands.self_of_nhds)).2)

include hM hu hy in
theorem chartBase_lands :
    ∀ᶠ a in (I : Filter ℕ), M.Plot (P.chartBase a) ∧
      (∀ᶠ t in 𝓝 0, P.chartBase a t ∈ (P.B.Y a : Set X)) ∧
      M.chart L.j ∘ P.chartBase a =ᶠ[𝓝 0] P.chartCoordinates a := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  filter_upwards [D.projection_into_component hM hu hy P.close P.gap P.N P.B,P.N.system.zero,
    (P.limit hu hy).eventually D.parameter_analytic.eventually_analyticAt,
    ht.eventually L.chart.eventually_nhds] with a h hn hp hj
  let C := P.N.chart a
  have hc : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have ht := (hc.eventually h).and (C.eventually_locus hn)
  have he : M.chart L.j ∘ P.chartBase a =ᶠ[𝓝 0] P.chartCoordinates a := ht.mono fun _ h => (h.1 h.2).1
  have ha : AnalyticAt ℂ (P.chartCoordinates a) 0 := (FrameTuple.analytic_base n r _).comp C.analytic
  refine ⟨⟨L.j,(hp.continuousAt.tendsto.comp hc).eventually hj,ha.congr he.symm⟩,
    ht.mono fun _ h => (h.1 h.2).2,he⟩

include hM hu hy in
theorem component_parameters : ∀ᶠ a in (I : Filter ℕ),
    let k := Locus.dimension P.B.N.s
    (k : ℤ) ≤ sdim (P.B.Y a) ∧
    ∃ (p : Vec (Locus.dimension P.N.s) → Vec k) (S : Vec k → Mat r) (H : Vec k → Vec n),
      AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧ AnalyticAt ℂ S 0 ∧ AnalyticAt ℂ H 0 ∧
      P.chartCoordinates a =ᶠ[𝓝 0] H ∘ p ∧
      ∀ᶠ t in 𝓝 0, P.chartFlag a t = (P.jetMap a t)⁻¹ * S (p t) := by
  let K := D.S ∘ L.q
  have hK : AnalyticAt ℂ K (M.chart L.j x) := (analyticAt_matrix D.frame.analytic).comp_of_eq L.analytic L.origin
  have hb := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.chartBase_lands hM hu hy,hb.mem,P.B.immersedPlot hb hu.2 hM,
    (P.limit_base hM hu hy).eventually hK.eventually_analyticAt] with a hf hm hB hK
  change Nonempty (M.ImmersedPlot (P.B.Y a) (b (z a)) _) at hB
  rw [← P.chartBase_zero] at hB
  obtain ⟨B⟩ := hB
  obtain ⟨_,hp,hrec⟩ := B.toLocalPlot.factor hf.1 hf.2.1
  let p := B.q ∘ M.chart B.j ∘ P.chartBase a
  let H := M.chart L.j ∘ B.g
  have he : B.g 0 = b (z a) := B.center.trans (P.chartBase_zero a)
  have hH : AnalyticAt ℂ H 0 := B.plot.analytic_chart (he.symm ▸ hm.2)
  have hh : P.chartCoordinates a =ᶠ[𝓝 0] H ∘ p := hf.2.2.symm.trans (hrec.mono fun _ h => congrArg _ h)
  have hdim := M.immersion_dim_le (M.height_lt_top (whole X)) B.lands B.chart
    (B.plot.analytic_chart B.chart.self_of_nhds) B.immersed
  refine ⟨hdim,p,K ∘ H,H,B.analytic.comp_of_eq hp rfl,B.origin,
    hK.comp_of_eq hH (congrArg (M.chart L.j) he),hH,hh,?_⟩
  filter_upwards [hh] with t ht
  change D.residueFlag _ = _ * K (H (p t))
  rw [show H (p t) = P.chartCoordinates a t from ht.symm]
  exact D.residueFlag_eq _

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
