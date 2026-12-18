import ZilberPink.MarkedDescent
import ZilberPink.GeometryDimensions
import ZilberPink.FlatFlag

/-!
# Hodge sheets on a smooth curve

A real vector of weight zero is of type (0,0) exactly when it
belongs to the zeroth filtration step. Its Hodge locus in one
marking is therefore analytic along each plot. At a point with
a single local parameter the sheet either fills a neighborhood
or has at most the center in that neighborhood.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  {S : Set X} {x i : X}

theorem ProjectiveModel.LocalPlot.near_on_of_eventually (L : M.LocalPlot S x d) (hx : x ∈ S)
    {P : X → Prop} (h : ∀ᶠ t in 𝓝 (0 : Vec d), P (L.g t)) :
    M.Near x (fun y => y ∈ S → P y) := by
  have hj := (L.recovers.self hx).1
  obtain ⟨U, hU, hr⟩ := L.recovers.in_chart hj
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto
  refine ⟨L.j, hj, _, Filter.inter_mem hU (ht.eventually h), fun y hy h' hyS => ?_⟩
  exact (hr y hy h'.1 hyS).2 ▸ h'.2

/-- Reality exchanges the two sides of the weight-zero splitting. -/
theorem Polarized.piece_zero_iff_step {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hB : Polarized 0 a Q B) {v : Vec r} (hv : star v = v) :
    v ∈ piece a B 0 ↔ v ∈ step a B 0 := by
  refine ⟨fun h => piece_le_step le_rfl h, fun h => ?_⟩
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have hp := SplitAnalytic.projector_kills a B hB 1 (show v ∈ step a B (0 + 1 - 1) by simpa using h)
  rw [hv, SplitAnalytic.projector, SplitAnalytic.op, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hp
  have he := congrArg (B⁻¹).mulVec hp
  rw [Matrix.mulVec_mulVec, B.nonsing_inv_mul hu, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  refine ⟨(B⁻¹).mulVec v, ?_, by rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv hu, Matrix.one_mulVec]⟩
  intro j hj
  change a j ≠ 0 at hj
  by_cases hneg : ¬ 0 ≤ a j
  · exact (mem_step_iff a B hu 0 v).mp h j hneg
  have hpos : 1 ≤ a j := by omega
  simpa [Matrix.mulVec_diagonal, SplitAnalytic.above, hpos] using congrFun he j

namespace Variation

variable (V : Variation M r) {L : Subvariety X} {v : Vec r}

/-- One vector of holomorphic functions tests a fixed real vector
in the original flat marking. -/
theorem hodge_equations_on_plot (hw : V.weight = 0) (hv : star v = v) {f : Vec d → X}
    (hf : M.Plot f) (hi : f 0 ∈ V.patch i) :
    ∃ g : Vec d → Vec r, AnalyticAt ℂ g 0 ∧
      ∀ᶠ t in 𝓝 (0 : Vec d), v ∈ piece V.label (V.H i (f t)) 0 ↔ g t = 0 := by
  have hp := hf.eventually_of_near (V.openPatch i _ hi)
  obtain ⟨B, hB⟩ := V.transversality i d f hf hp
  let g := fun t j => if 0 ≤ V.label j then 0 else ((B t)⁻¹).mulVec v j
  have ha : AnalyticAt ℂ g 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases hj : 0 ≤ V.label j
    · simp only [if_pos hj]
      exact analyticAt_const
    · simp only [if_neg hj, Matrix.mulVec, dotProduct]
      exact Finset.analyticAt_fun_sum _ fun l _ =>
        (analytic_inverse_frame hB.analytic hB.flags.self_of_nhds.1 j l).fun_mul analyticAt_const
  refine ⟨g, ha, ?_⟩
  filter_upwards [hp, hB.flags] with t ht hflag
  have hpol := V.polarized i _ ht
  rw [hw] at hpol
  have he : step V.label (B t) 0 = step V.label (V.H i (f t)) 0 := hflag.2 0
  rw [hpol.piece_zero_iff_step hv, ← he, mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hflag.1)]
  constructor
  · intro h
    funext j
    by_cases hj : 0 ≤ V.label j
    · exact if_pos hj
    · exact (if_neg hj).trans (h j hj)
  · intro h j hj
    simpa only [g, if_neg hj, Pi.zero_apply] using congrFun h j

private theorem one_parameter_zeros {g : Vec 1 → Vec r} (ha : AnalyticAt ℂ g 0) :
    (∀ᶠ t in 𝓝 (0 : Vec 1), g t = 0) ∨ (∀ᶠ t in 𝓝 (0 : Vec 1), g t = 0 → t = 0) := by
  let q : ℂ → Vec 1 := fun z _ => z
  have hq : AnalyticAt ℂ q 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hr (t : Vec 1) : q (t 0) = t := funext fun j => congrArg t (Subsingleton.elim 0 j)
  have ht : Tendsto (fun t : Vec 1 => t 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto _
  rcases (ha.comp_of_eq hq rfl).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    simpa only [Function.comp_apply, hr] using ht.eventually h
  · right
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h)] with t h'
    intro hz
    have he : t 0 = 0 := by
      by_contra hn
      apply h' hn
      simpa only [Function.comp_apply, hr] using hz
    rw [← hr t, he]
    rfl

/-- The curve parametrization may be of the subvariety itself or
of a larger set containing it. -/
theorem boundedSheetAlternative_of_local_curve (hw : V.weight = 0) (hx : x ∈ (L : Set X))
    (hi : x ∈ V.patch i) (hL : (L : Set X) ⊆ S) (P : M.LocalPlot S x 1) (K : ℕ) :
    V.BoundedSheetAlternative L i x K := by
  letI := M.t1
  intro v hv _
  by_cases hpoint : (L : Set X) ⊆ {x}
  · by_cases h : v ∈ piece V.label (V.H i x) 0
    · left
      exact (V.openPatch i _ hi).mono fun y _ hy _ => (mem_singleton_iff.mp (hpoint hy)).symm ▸ h
    · right
      refine ⟨∅, isClosed_empty, fun hn => hn hx, (V.openPatch i _ hi).mono ?_⟩
      exact fun y _ hy _ hh => h (mem_singleton_iff.mp (hpoint hy) ▸ hh)
  obtain ⟨g, ha, he⟩ := V.hodge_equations_on_plot hw hv.real P.plot (P.center.symm ▸ hi)
  rcases one_parameter_zeros ha with hz | hz
  · left
    have hh := P.near_on_of_eventually (hL hx) (P := fun y => v ∈ piece V.label (V.H i y) 0)
      ((he.and hz).mono fun _ h => h.1.mpr h.2)
    exact hh.mono fun _ h hy _ => h (hL hy)
  · right
    refine ⟨{x}, isClosed_singleton, hpoint, ?_⟩
    have hh : M.Near x (fun y => y ∈ S → v ∈ piece V.label (V.H i y) 0 → y = x) := by
      apply P.near_on_of_eventually (hL hx)
      filter_upwards [he, hz] with t ht hzero hmem
      rw [hzero (ht.mp hmem), P.center]
    exact hh.mono fun _ h hy _ hmem => mem_singleton_iff.mpr (h (hL hy) hmem)

variable [IrreducibleSpace X] {G : Set (Mat r)} {I : Type*} {l : Filter I} {t : I → X} {j : Fin n}

/-- On a smooth curve no component or sheet hypothesis is needed
for ordinary marked descent. -/
theorem marked_descent_curve [l.NeBot] (hM : M.StableOverAlgebraics) (hs : M.Smooth)
    (hd : sdim (whole X) = 1) (hc : AnalyticCover M univ) (hi : x ∈ V.patch i)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i,
      V.markedGroup i x ⊆ V.markedGroup i y ∧ V.markedGroup i y ⊆ G ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  have hx : x ∈ (L : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  have hdim : (Order.height (whole X)).toNat = 1 := by
    unfold sdim at hd
    exact_mod_cast hd
  have hs' : M.SmoothOfDim 1 := hdim ▸ hs.2
  obtain ⟨P⟩ := hs'.exists_local_plot x
  exact V.marked_descent hM (ProjectiveModel.analyticCover_of_dim_le_one hs hd.le hc L) hi
    (fun m k K => (V.tensorVariation m k).boundedSheetAlternative_of_local_curve rfl hx hi (subset_univ _) P K)
    he hxj hj ht hq hG hg

end Variation
end ZilberPink.Coordinates
