import ZilberPink.SheetDescent
import ZilberPink.BoundedPresentation

/-!
# A sufficient local image condition for marked descent

A bounded presentation gives closed projections and locally flat
coordinates. We ask in addition that off a proper closed subset
of the subvariety, each classical neighborhood upstairs projects
onto a relative neighborhood downstairs. This can be checked on
dominating components. On one local parametrization the identity
principle then gives the alternative for each fixed Hodge class.
The openness condition is additional geometric input.
-/

namespace ZilberPink.Coordinates

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  {x i : X} {L : Subvariety X}

theorem ProjectiveModel.Near.and {P Q : X → Prop} (hp : M.Near x P) (hq : M.Near x Q) :
    M.Near x (fun y => P y ∧ Q y) := by
  obtain ⟨j, hj, U, hU, hu⟩ := hp
  obtain ⟨W, hW, hw⟩ := hq.in_chart hj
  exact ⟨j, hj, U ∩ W, Filter.inter_mem hU hW, fun y hy h => ⟨hu y hy h.1, hw y hy h.2⟩⟩

private theorem eventually_on_plot {f : Vec d → X} {t : Vec d} {P : X → Prop}
    (hf : M.Plot (fun v => f (t + v))) (h : M.Near (f t) P) : ∀ᶠ y in 𝓝 t, P (f y) := by
  have he := hf.eventually_of_near (P := P) (by simpa using h)
  have ht : Tendsto (fun y => y - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun y : Vec d => y - t)).tendsto t
  simpa using ht.eventually he

namespace Variation.BoundedPresentation

variable {V : Variation M r} {K : ℕ} (B : V.BoundedPresentation K)

/-- Relative classical openness of the projection at a single point. -/
def OpenAtOver (L : Subvariety X) (z : B.Y) : Prop :=
  ∀ U ∈ @nhds B.Y B.cla z, M.Near (B.q z) (fun y => y ∈ (L : Set X) → y ∈ B.q '' U)

/-- Allow a proper closed exceptional locus, including images
of components that do not dominate the subvariety. -/
def GenericallyOpenOver (L : Subvariety X) : Prop :=
  ∃ A : Set X, IsClosed A ∧ ¬ (L : Set X) ⊆ A ∧
    ∀ z, B.q z ∈ (L : Set X) → B.q z ∉ A → B.OpenAtOver L z

/-- Check generic openness on the irreducible sets dominating
the subvariety. Their exceptional closed sets may differ. -/
theorem genericallyOpenOver_of_components (hL : @IsClosed B.Y B.zar (B.q ⁻¹' (L : Set X)))
    (ho : ∀ C : Set B.Y, @IsClosed B.Y B.zar C → @IsIrreducible B.Y B.zar C →
      B.q '' C = (L : Set X) → ∃ A : Set X, IsClosed A ∧ ¬ (L : Set X) ⊆ A ∧
        ∀ z ∈ C, B.q z ∉ A → B.OpenAtOver L z) : B.GenericallyOpenOver L := by
  classical
  letI : TopologicalSpace B.Y := B.zar
  letI : NoetherianSpace B.Y := B.noetherian
  obtain ⟨T, hT, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hL
  letI : Finite T := hT.to_subtype
  have aux (C : T) : ∃ A : Set X, IsClosed A ∧ ¬ (L : Set X) ⊆ A ∧
      ∀ z ∈ C.val, B.q z ∉ A → B.OpenAtOver L z := by
    by_cases h : (L : Set X) ⊆ B.q '' C.val
    · have hsub : C.val ⊆ B.q ⁻¹' (L : Set X) := he.symm ▸ subset_sUnion_of_mem C.property
      exact ho _ (hcl _ C.property) (hir _ C.property)
        (Subset.antisymm (image_subset_iff.mpr hsub) h)
    · exact ⟨_, B.closed_map _ (hcl _ C.property), h, fun z hz hn => (hn ⟨z, hz, rfl⟩).elim⟩
  choose A ha hn hu using aux
  refine ⟨⋃ C, A C, isClosed_iUnion_of_finite ha, ?_, ?_⟩
  · intro h
    have hfin := finite_range A
    have hcov : (L : Set X) ⊆ ⋃₀ (hfin.toFinset : Set (Set X)) := by
      rwa [hfin.coe_toFinset, sUnion_range]
    obtain ⟨Z, hZ, hle⟩ := isIrreducible_iff_sUnion_isClosed.mp L.isIrreducible hfin.toFinset
      (fun Z hZ => by obtain ⟨C, rfl⟩ := hfin.mem_toFinset.mp hZ; exact ha C) hcov
    obtain ⟨C, rfl⟩ := hfin.mem_toFinset.mp hZ
    exact hn C hle
  · intro z hz hnot
    change z ∈ B.q ⁻¹' (L : Set X) at hz
    rw [he] at hz
    obtain ⟨C, hC, hzC⟩ := hz
    exact hu ⟨C, hC⟩ z hzC (fun h => hnot (mem_iUnion.mpr ⟨⟨C, hC⟩, h⟩))

/-- Local flat coordinates upstairs descend to the specified marking,
using the locally constant transition matrix at the given point. -/
theorem hodge_near_of_openAtOver (p : V.BoundedClass K) (ho : B.OpenAtOver L (B.π p)) :
    M.Near p.x (fun y => y ∈ (L : Set X) → y ∈ V.patch p.chart →
      p.v ∈ piece V.label (V.H p.chart y) 0) := by
  letI : TopologicalSpace B.Y := B.cla
  obtain ⟨j, u, hh⟩ := B.local_chart (B.π p)
  obtain ⟨b, hb, hbj, hbu⟩ := hh.self_of_nhds
  have hbx : b.x = p.x := (B.base b).symm.trans ((congrArg B.q hb).trans (B.base p))
  have hj : p.x ∈ V.patch j := by simpa only [hbx, hbj] using b.mem
  have ht : ((V.change p.chart j p.x).map (Int.castRingHom ℂ)).mulVec u = p.v := by
    simpa only [hbx, hbj, hbu] using B.transition b p hb
  have hn := ho _ hh
  rw [B.base p] at hn
  apply (hn.and (V.locallyConstant p.chart j p.x p.mem hj)).mono
  intro y h hy hi
  obtain ⟨z, ⟨c, hc, hcj, hcu⟩, hz⟩ := h.1 hy
  have hcy : c.x = y := (B.base c).symm.trans ((congrArg B.q hc).trans hz)
  have hj' : y ∈ V.patch j := by simpa only [hcy, hcj] using c.mem
  rw [← V.compatibility p.chart j y hi hj' 0]
  exact ⟨u, by simpa only [hcy, hcj, hcu] using c.hodge, by rw [h.2, ht]⟩

/-- A single local parametrization recovering nearby points suffices.
A Hodge point outside the exceptional closed set supplies an open
piece of the fixed sheet, so all its analytic equations vanish. -/
theorem boundedSheetAlternative (ho : B.GenericallyOpenOver L) (hw : V.weight = 0)
    (hx : x ∈ (L : Set X)) (hi : x ∈ V.patch i) (P : M.LocalPlot (L : Set X) x d) :
    V.BoundedSheetAlternative L i x K := by
  obtain ⟨A, hA, hn, hOpen⟩ := ho
  intro v hv hK
  have hi' : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  obtain ⟨g, ha, he⟩ := V.hodge_equations_on_plot hw hv.real P.plot hi'
  have hp := P.plot.eventually_of_near (V.openPatch i _ hi')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (he.and (ha.eventually_analyticAt.and (P.plot.eventually_plot.and (P.lands.and hp))))
  let U := Metric.ball (0 : Vec d) ε
  have h₀ : U ∈ 𝓝 (0 : Vec d) := Metric.ball_mem_nhds _ hε
  by_cases h : ∃ t ∈ U, v ∈ piece V.label (V.H i (P.g t)) 0 ∧ P.g t ∉ A
  · left
    obtain ⟨t, ht, hv', hnot⟩ := h
    let p : V.BoundedClass K :=
      ⟨P.g t, i, (hball ht).2.2.2.2, v, hv, hv', hK⟩
    have hb : B.q (B.π p) = P.g t := B.base p
    have ho' := hOpen (B.π p) (hb.symm ▸ (hball ht).2.2.2.1) (hb.symm ▸ hnot)
    have hnear := B.hodge_near_of_openAtOver p ho'
    have hloc := eventually_on_plot (hball ht).2.2.1 hnear
    have hz : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht, hloc] with y hy hy'
      exact (hball hy).1.mp (hy' (hball hy).2.2.2.1 (hball hy).2.2.2.2)
    have hg : AnalyticOnNhd ℂ g U := fun _ hy => (hball hy).2.1
    have heq := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (Metric.isConnected_ball hε).isPreconnected ht hz
    apply P.near_on_of_eventually hx
    filter_upwards [h₀] with y hy _
    exact (hball hy).1.mpr (heq hy)
  · right
    refine ⟨A, hA, hn, P.near_on_of_eventually hx ?_⟩
    filter_upwards [h₀] with t ht _ hv'
    exact by_contra fun hnot => h ⟨t, ht, hv', hnot⟩

end Variation.BoundedPresentation

namespace Variation

variable (V : Variation M r) [IrreducibleSpace X] {G : Set (Mat r)}
  {I : Type*} {l : Filter I} {t : I → X} {j : Fin n}

/-- Ordinary marked descent from presentations generically open
over the arithmetic envelope and one local parametrization. -/
theorem marked_descent_of_presentations [l.NeBot] (hM : M.StableOverAlgebraics)
    (hc : AnalyticCover M (L : Set X)) (hi : x ∈ V.patch i) (P : M.LocalPlot (L : Set X) x d)
    (hs : ∀ m k K, ∃ B : (V.tensorVariation m k).BoundedPresentation K, B.GenericallyOpenOver L)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i,
      V.markedGroup i x ⊆ V.markedGroup i y ∧ V.markedGroup i y ⊆ G ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  have hx : x ∈ (L : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  apply V.marked_descent hM hc hi _ he hxj hj ht hq hG hg
  intro m k K
  obtain ⟨B, ho⟩ := hs m k K
  exact B.boundedSheetAlternative ho rfl hx hi P

end Variation
end ZilberPink.Coordinates
