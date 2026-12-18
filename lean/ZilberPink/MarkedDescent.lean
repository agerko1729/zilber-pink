import ZilberPink.ArithmeticDensity
import ZilberPink.CompatibleFlag
import ZilberPink.SmoothCover
import ZilberPink.TensorOrbit
import ZilberPink.TwistBalanced
import ZilberPink.TwistVariation

/-!
# Descent of a marked group inclusion at an ordinary limit

Take algebraic points in a subvariety converging to a point with
arithmetic closure equal to that subvariety. A rational group
containing all their point groups in a fixed marking contains a
generic point group in the same marking. The geometric hypothesis
is a local alternative for a single bounded Hodge class in that
marking. The proof uses the integral line detector and arithmetic
density. It does not transfer the detector between sheets.
-/

namespace ZilberPink.Coordinates

open Filter Module Set Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {I : Type*} {l : Filter I} {t : I → X} {x i : X} {j : Fin n}

theorem ProjectiveModel.Near.eventually_of_chart_tendsto {P : X → Prop} (h : M.Near x P)
    (hxj : M.rep x j ≠ 0) (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x))) : ∀ᶠ s in l, P (t s) := by
  obtain ⟨U, hU, hp⟩ := h.in_chart hxj
  exact (hj.and (ht.eventually hU)).mono fun s hs => hp (t s) hs.1 hs.2

namespace Variation

variable (V : Variation M r) {L : Subvariety X} {G : Set (Mat r)}

/-- A local consequence of algebraicity and purity of the components
of bounded Hodge classes over a smooth locus. Use this in weight zero.
Either this fixed flat vector is of type (0,0) throughout a relative
neighborhood, or its Hodge points there lie in a proper closed locus
of the subvariety. A finite union of proper closed loci suffices by
irreducibility. The condition is imposed separately on each sheet. -/
def BoundedSheetAlternative (L : Subvariety X) (i x : X) (K : ℕ) : Prop :=
  ∀ v : Vec r, IntegralVec v → (pairing (V.Q i) v v).re ≤ (K : ℝ) →
    M.Near x (fun y => y ∈ (L : Set X) → y ∈ V.patch i → v ∈ piece V.label (V.H i y) 0) ∨
    ∃ A : Set X, IsClosed A ∧ ¬ (L : Set X) ⊆ A ∧
      M.Near x (fun y => y ∈ (L : Set X) → y ∈ V.patch i → v ∈ piece V.label (V.H i y) 0 → y ∈ A)

/-- Arithmetic density excludes the proper closed locus alternative. -/
theorem near_hodge_of_limit [l.NeBot] (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) {v : Vec r} {K : ℕ}
    (hv : IntegralVec v) (hK : (pairing (V.Q i) v v).re ≤ (K : ℝ))
    (hs : V.BoundedSheetAlternative L i x K)
    (hh : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ v ∈ piece V.label (V.H i (t s)) 0) :
    M.Near x (fun y => y ∈ (L : Set X) → y ∈ V.patch i → v ∈ piece V.label (V.H i y) 0) := by
  rcases hs v hv hK with h | ⟨A, hA, hn, h⟩
  · exact h
  have ha : ∀ᶠ s in l, t s ∈ A := by
    filter_upwards [h.eventually_of_chart_tendsto hxj hj ht, hh] with s h₁ h₂
    exact h₁ h₂.1 h₂.2.1 h₂.2.2
  exact (hn (he ▸ hM.arithmeticClosure_subset_of_tendsto hxj hj ht hq hA ha)).elim

/-- In the reference marking, the detector itself tests containment.
One reference torus supplies the scalar part of every point torus. -/
theorem markedGroup_subset_iff_balanced (hG : RationalGroup G) (b : LineDetector G)
    {z y : X} (hz : z ∈ V.patch i) (hg : V.markedGroup i z ⊆ G) (hy : y ∈ V.patch i) :
    V.markedGroup i y ⊆ G ↔ Balanced V.weight V.label (V.H i y) b.v := by
  let e := V.transition hz hz
  have hl : e.l = 1 := by simp [e, transition, V.id_change i z hz]
  have hv : e.v = 1 := by simp [e, transition, V.id_change i z hz]
  have h := b.containment_iff e (V.transition_integral hz hz) hG (V.polarized i z hz).basis
    ((torus_le_pointGroup _ _ _).trans hg) (V.polarized i y hy)
  simp only [MapsTo, RationalChange.act, hl, hv, one_mul, mul_one, LineDetector.vector,
    rho_one, Matrix.one_mulVec] at h
  exact h

/-- Containment persists locally for exactly the same rational
group and flat marking as along the converging algebraic points. -/
theorem near_markedGroup_of_limit [l.NeBot] (hM : M.StableOverAlgebraics)
    (hs : ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative L i x K)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    M.Near x (fun y => y ∈ (L : Set X) → y ∈ V.patch i → V.markedGroup i y ⊆ G) := by
  obtain ⟨s, _, hz, hsub⟩ := hg.exists
  obtain ⟨b⟩ := exists_lineDetector hG
  have hb := (V.markedGroup_subset_iff_balanced hG b hz hsub hz).mp hsub
  have hsupport := Twist.supported_of_balanced (V.polarized i _ hz).basis hb
  let W := V.tensorVariation b.m b.k
  let v := Twist.proj b.m b.k V.weight b.v
  have hv : IntegralVec v := fun a => b.integral (Twist.idx r b.m b.k V.weight a)
  have hiff (y : X) (hy : y ∈ V.patch i) :
      V.markedGroup i y ⊆ G ↔ v ∈ piece W.label (W.H i y) 0 :=
    (V.markedGroup_subset_iff_balanced hG b hz hsub hy).trans
      (Twist.balanced_iff_piece (V.polarized i y hy).basis hsupport)
  obtain ⟨K, hK⟩ := exists_nat_ge (pairing (W.Q i) v v).re
  have hh : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ W.patch i ∧ v ∈ piece W.label (W.H i (t s)) 0 :=
    hg.mono fun s h => ⟨h.1, h.2.1, (hiff (t s) h.2.1).mp h.2.2⟩
  have h := W.near_hodge_of_limit hM he hxj hj ht hq hv hK (hs b.m b.k K) hh
  exact h.mono fun y hy hL hi => (hiff y hi).mpr (hy hL hi)

variable [IrreducibleSpace X]

/-- A maximal group realizing the orbit rank at the center can
be found in any prescribed classical neighborhood. -/
theorem exists_max_group_near (hc : AnalyticCover M (L : Set X))
    (hx : x ∈ (L : Set X)) (hi : x ∈ V.patch i) {P : X → Prop} (hp : M.Near x P) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i, P y ∧ V.markedGroup i x ⊆ V.markedGroup i y ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  let f := (C.chart j).f
  have hnear (R : X → Prop) (hR : M.Near (f t) R) : ∀ᶠ y in 𝓝 t, R (f y) := by
    have h : ∀ᶠ v in 𝓝 (0 : Vec (C.chart j).d), R (f (t + v)) :=
      ((ha j).2.2 t ht).eventually_of_near (P := R) (by simpa using hR)
    have hshift : Tendsto (fun v => v - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const :
        Continuous (fun v : Vec (C.chart j).d => v - t)).tendsto t
    simpa using hshift.eventually h
  obtain ⟨ε, he, hball⟩ := Metric.mem_nhds_iff.mp
    ((hnear P hp).and ((hnear _ (V.openPatch i _ hi)).and ((ha j).1.mem_nhds ht)))
  obtain ⟨u, hu, hg, hr⟩ := V.exists_largest_on_marked_chart C ha j Metric.isOpen_ball
    (Metric.isConnected_ball he) (fun _ h => (hball h).2.2) (fun _ h => (hball h).2.1)
  have hy := (hball hu).2.1
  obtain ⟨hle, ha'⟩ := hr t (Metric.mem_ball_self he)
  exact ⟨f u, C.lands j (hball hu).2.2, hy, (hball hu).1, hle, (V.chart_finrank hy).trans hg,
    (V.chart_orbitRank hy).trans (hr u hu).2, ha'⟩

/-- Ordinary descent in a fixed marking. The same rational group
contains a generic point group whose orbit rank is already the
generic orbit dimension at the limiting flag. -/
theorem marked_descent [l.NeBot] (hM : M.StableOverAlgebraics)
    (hc : AnalyticCover M (L : Set X)) (hi : x ∈ V.patch i)
    (hs : ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative L i x K)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i,
      V.markedGroup i x ⊆ V.markedGroup i y ∧ V.markedGroup i y ⊆ G ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  have hx : x ∈ (L : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  have hp := V.near_markedGroup_of_limit hM hs he hxj hj ht hq hG hg
  obtain ⟨y, hyL, hy, hm, hxy, hr⟩ := V.exists_max_group_near hc hx hi hp
  exact ⟨y, hyL, hy, hxy, hm hyL hy, hr⟩

end Variation
end ZilberPink.Coordinates
