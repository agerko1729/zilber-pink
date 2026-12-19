import ZilberPink.AARInput

/-!
# Separated samples from displacement

The original samples need no gap. The displaced points are
separated as singletons, remain inside the arithmetic input
and preserve the extended graph to negligible error.
-/

namespace ZilberPink.Coordinates

open Filter Precision Separation MvPolynomial
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y t : ℕ → X} {j : Fin n} {A : Set X}

theorem ProjectiveModel.BaseSamples.mem_of_negligible {Z : ℕ → Subvariety X}
    (hb : M.BaseSamples I u g j Z t) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ i, Moderate I u g (fun a => M.chart j (y a) i))
    (hc : ∀ i, Negligible I u g (fun a => M.chart j (y a) i - M.chart j (t a) i))
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ A ∧ M.rep (y a) j ≠ 0) :
    ∀ᶠ a in (I : Filter ℕ), t a ∈ A := by
  obtain ⟨E,hE,hdef⟩ := hA
  change Finset (JetRing n) at E
  have hf (q) (hq : q ∈ E) : ∀ᶠ a in (I : Filter ℕ), eval (M.rep (t a)) q = 0 := by
    obtain ⟨⟨_,hd⟩,ha⟩ := hE q hq
    have he : ∀ᶠ a in (I : Filter ℕ), eval (M.chart j (y a)) q = 0 := by
      filter_upwards [hy] with a hy
      rw [hdef] at hy
      exact (M.chart_zero_homogeneous hd hy.2).mpr (hy.1.2 q hq)
    have ht := hb.gap.eventually_zero_of_near hu hm hc (lowHeight_const hu.2 ha) he
    filter_upwards [ht,hb.mem] with a he hm
    exact (M.chart_zero_homogeneous hd hm.2).mp he
  rw [hdef]
  exact ((eventually_all_finset E).mpr hf).mono fun _ he => ⟨Set.mem_univ _,he⟩

namespace Variation.ArithmeticPatch

variable [IrreducibleSpace X] {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d}
    {D : V.ArithmeticPatch L}

theorem HasDisplacedLie.separated (hl : D.HasDisplacedLie I u g y)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hy' : ∀ᶠ a in (I : Filter ℕ), y a ∈ A) :
    ∃ t : ℕ → X, Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      (∀ᶠ a in (I : Filter ℕ), t a ∈ A) ∧ M.BaseSamples I u g L.j (M.pointsOf t) t ∧
      D.HasDisplacedLie I u g t ∧ ∀ i, Negligible I u g (fun a => D.flagGraph (y a) i - D.flagGraph (t a) i) := by
  obtain ⟨v,hv,he,hgap,N,B,hB⟩ := hl
  let z := D.lift ∘ v
  let t := L.g ∘ L.q ∘ v
  let j : Fin n ↪ Fin (n+r*r) := Fin.castAddEmb (r*r)
  have hb (a) : z a ∘ j = v a := FrameTuple.base_pack _ _
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have ha : Tendsto (M.chart L.j ∘ y) (I : Filter ℕ) (𝓝 (M.chart L.j x)) :=
    (M.continuousAt_chart hj).tendsto.comp hy
  have hc (i) : Negligible I u g (fun a => M.chart L.j (y a) i - v a i) := by
    apply (he (j i)).congr
    exact .of_forall fun a => congrArg₂ (· - ·) (congrFun (FrameTuple.base_pack _ _) i) (congrFun (hb a) i)
  have hq : Tendsto (L.q ∘ v) (I : Filter ℕ) (𝓝 0) :=
    L.origin ▸ L.analytic.continuousAt.tendsto.comp (tendsto_of_negligible_coords hu ha hc)
  have ht : Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) := by
    have h := L.plot.continuousAt_point.tendsto.comp hq
    rw [Function.comp_apply,L.center] at h
    exact h
  have hcoords : ∀ᶠ a in (I : Filter ℕ), M.rep (t a) L.j ≠ 0 ∧ M.chart L.j (t a) = z a ∘ j :=
    ((hq.eventually L.chart).and hv).mono fun a h => ⟨h.1,h.2.trans (hb a).symm⟩
  have hs := ProjectiveModel.baseSamples_of_gap j hgap hcoords
  have hj' : M.Near x (fun w => M.rep w L.j ≠ 0) := ⟨L.j,hj,Set.univ,univ_mem,fun _ h _ => h⟩
  have hmem := hs.mem_of_negligible hu (fun i => Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp ha i))
    (fun i => (hc i).congr (hv.mono fun a h => congrArg (M.chart L.j (y a) i - ·) (congrFun h.symm i)))
    hA (hy'.and (hj'.eventually_of_tendsto hy))
  have heq : D.graph ∘ t =ᶠ[(I : Filter ℕ)] z := hv.mono fun _ h => congrArg D.lift h
  refine ⟨t,ht,hmem,hs,⟨v,hv,?_,hgap,N,B,hB⟩,?_⟩
  · intro i
    exact (negligible_zero I u g).congr (heq.mono fun _ h => (sub_eq_zero.mpr (congrFun h i)).symm)
  intro i
  apply (negligible_analytic_coords hu (D.germAnalytic_graph.continuousAt.tendsto.comp hy)
    he D.extendFrame_analytic i).congr
  exact heq.mono fun a h => congrArg (fun w => D.flagGraph (y a) i - D.extendFrame w i) h.symm

end Variation.ArithmeticPatch
end ZilberPink.Coordinates
