import ZilberPink.ArithmeticLocalPlot
import ZilberPink.LocalGroupContainment
import ZilberPink.SmoothMarkedDescent
import ZilberPink.TensorOrbit

/-!
# Marked descent using closed integral tensor orbits

Intersect the given rational group with a largest nearby point
group in the original marking. The algebraic approximants force
the transported locus for this intersection to contain the
arithmetic closure of the center. A dimension comparison then
gives containment in the original marking.
-/

namespace ZilberPink.Coordinates

open Filter Set Module
open scoped Topology

variable {r : ℕ} {G H : Set (Mat r)}

theorem RationalGroup.inter (hG : RationalGroup G) (hH : RationalGroup H) :
    RationalGroup (G ∩ H) := by
  refine ⟨?_, ⟨hG.one_mem, hH.one_mem⟩, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := hG.equations
    obtain ⟨F, hF⟩ := hH.equations
    refine ⟨E ∪ F, ?_⟩
    rw [hE, hF]
    ext T
    constructor
    · rintro ⟨⟨hd, h⟩, _, k⟩
      exact ⟨hd, fun f hf => hf.elim (h f) (k f)⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, fun f hf => h f (Or.inl hf)⟩, hd, fun f hf => h f (Or.inr hf)⟩
  · intro S hS T hT
    exact ⟨hG.mul_mem S hS.1 T hT.1, hH.mul_mem S hS.2 T hT.2⟩
  · intro T hT
    obtain ⟨U, hU, hTU, hUT⟩ := hG.inverse_mem T hT.1
    exact ⟨U, ⟨hU, Matrix.inv_eq_right_inv hTU ▸ hH.inv_mem hT.2⟩, hTU, hUT⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x i : X}

/-- A rational target need only contain a reference point group.
It need not be the point group of any fiber. -/
theorem isClosed_transported_of_tensorOrbits (hc : V.ClosedTensorOrbits)
    (hi : x ∈ V.patch i) (hG : RationalGroup G) (hx : V.markedGroup i x ⊆ G) :
    IsClosed (V.transported i G) := by
  obtain ⟨D⟩ := Tensor.exists_lineDetector hG
  have hT := (torus_le_pointGroup V.weight V.label (V.H i x)).trans hx
  have hd {y j : X} (hy : y ∈ V.patch j) (e : RationalChange r) (he : e.integral) :=
    D.containment_iff e he hG (V.polarized i x hi).basis hT (V.polarized j y hy)
  have heq : V.transported i G = V.orbitLocus i D.v := by
    ext y
    constructor
    · rintro ⟨j, hj, e, he, hp, hg⟩
      exact ⟨j, hj, D.vector e, ⟨e, he, hp, rfl⟩, (hd hj e he).mp hg⟩
    · rintro ⟨j, hj, _, ⟨e, he, hp, rfl⟩, hb⟩
      exact ⟨j, hj, e, he, hp, (hd hj e he).mpr hb⟩
  rw [heq]
  apply hc i x hi D.m D.k D.v D.integral D.ne
  let e := V.transition hi hi
  have hl : e.l = 1 := by simp [e, transition, V.id_change i x hi]
  have hv : e.v = 1 := by simp [e, transition, V.id_change i x hi]
  have he : MapsTo e.act (V.markedGroup i x) G := by
    intro T h
    simpa only [RationalChange.act, hl, hv, one_mul, mul_one] using hx h
  simpa only [Tensor.LineDetector.vector, hv, Tensor.rho_one, Matrix.one_mulVec] using
    (hd hi e (V.transition_integral hi hi)).mp he

variable {I : Type*} {l : Filter I} {t : I → X} {L : Subvariety X} {j : Fin n}

/-- The marked inclusion on the algebraic approximants persists
on a relative neighborhood in the arithmetic locus. -/
theorem near_markedGroup_of_tensorOrbits [l.NeBot] (hM : M.StableOverAlgebraics)
    (hi : x ∈ V.patch i) (hb : V.ClosedTensorOrbits)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    M.Near x (fun y => y ∈ (L : Set X) → V.markedGroup i y ⊆ G) := by
  obtain ⟨d, hP⟩ := hM.localPlot_arithmeticClosure x
  rw [he] at hP
  obtain ⟨P⟩ := hP
  obtain ⟨_, _, u, hu, hp, _, hn⟩ := V.exists_generic_local_group P hi
  have hy := (hp u hu).2.1
  let H := V.markedGroup i (P.g u)
  have hH : RationalGroup H := V.markedGroup_rational hy
  have hJ := hH.inter hG
  have ha : ∀ᶠ s in l, t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ H ∩ G := by
    filter_upwards [hg, hn.eventually_of_chart_tendsto hxj hj ht] with s hs h
    exact ⟨hs.2.1, subset_inter (h hs.1).2 hs.2.2⟩
  obtain ⟨s, hs, hsub⟩ := ha.exists
  have hc := V.isClosed_transported_of_tensorOrbits hb hs hJ hsub
  have hloc := hM.arithmeticClosure_subset_of_tendsto hxj hj ht hq hc
    (ha.mono fun _ h => V.mem_transported h.1 h.2)
  rw [he] at hloc
  have hr := V.transported_rank hJ (hloc (hp u hu).1)
  have hle : lieSpace hJ ≤ lieSpace hH := lieSpace_mono hJ hH inter_subset_left
  have hdim : finrank ℂ (lieSpace hH) ≤ finrank ℂ (lieSpace hJ) :=
    (V.chart_finrank hy).symm.le.trans hr
  have heq := Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) hdim)
  have hm : H ⊆ H ∩ G := hJ.pointGroup_subset_of_lie (V.polarized i _ hy).basis heq.ge
  exact hn.mono fun y h hyL => (h hyL).2.trans (hm.trans inter_subset_right)

/-- Closed tensor orbits suffice for ordinary marked descent,
including for singular arithmetic loci. -/
theorem marked_descent_of_tensorOrbits [IrreducibleSpace X] [l.NeBot]
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hi : x ∈ V.patch i) (hb : V.ClosedTensorOrbits)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i,
      V.markedGroup i x ⊆ V.markedGroup i y ∧ V.markedGroup i y ⊆ G ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  have hx : x ∈ (L : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  have hp := V.near_markedGroup_of_tensorOrbits hM hi hb he hxj hj ht hq hG hg
  obtain ⟨y, hyL, hy, hm, hxy, hr⟩ := V.exists_max_group_near_smooth hs hx hi hp
  exact ⟨y, hyL, hy, hxy, hm hyL, hr⟩

end Variation
end ZilberPink.Coordinates
