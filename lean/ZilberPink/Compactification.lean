import ZilberPink.AnalyticTransport
import ZilberPink.CompactCurve
import ZilberPink.TransportChart

/-!
# Transported loci on compact curves and their pullbacks

On a classically compact smooth curve with a connected analytic cover,
the local equations for a transported locus imply Zariski closedness.
Closedness passes to a variation with pointwise compatible polarized
lattices and point groups along a Zariski continuous map. In particular
this applies when the variation extends across a compactification.
Existence of such an extension is a separate geometric question.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {r : ℕ}

/-- An integral isometry carrying the first group into the second. -/
private def Transports (P : Matrix (Fin r) (Fin r) ℚ) (G : Set (Mat r))
    (Q : Matrix (Fin r) (Fin r) ℚ) (H : Set (Mat r)) : Prop :=
  ∃ e : RationalChange r, e.integral ∧
    (∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing P v u) ∧ MapsTo e.act G H

private theorem Transports.trans {P Q R : Matrix (Fin r) (Fin r) ℚ} {G H K : Set (Mat r)}
    (h : Transports P G Q H) (h' : Transports Q H R K) : Transports P G R K := by
  obtain ⟨e, he, hP, hG⟩ := h
  obtain ⟨d, hd, hQ, hH⟩ := h'
  refine ⟨d.comp e, RationalChange.integral_comp hd he, ?_, ?_⟩
  · intro v u
    change pairing R ((d.l * e.l).mulVec v) ((d.l * e.l).mulVec u) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ, hP]
  · intro T hT
    rw [d.comp_act]
    exact hH (hG hT)

private theorem transports_both {P Q : Matrix (Fin r) (Fin r) ℚ} {G H : Set (Mat r)}
    {e : RationalChange r} (he : e.integral)
    (hQ : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing P v u)
    (hG : e.act '' G = H) : Transports P G Q H ∧ Transports Q H P G := by
  refine ⟨⟨e, he, hQ, fun _ h => hG ▸ mem_image_of_mem _ h⟩,
    e.reverse, ⟨he.2, he.1⟩, ?_, ?_⟩
  · intro v u
    change pairing P (e.v.mulVec v) (e.v.mulVec u) = pairing Q v u
    rw [← hQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e.lv, Matrix.one_mulVec, Matrix.one_mulVec]
  · rw [← hG]
    rintro _ ⟨T, ht, rfl⟩
    rwa [e.reverse_act]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y m}
  (V : Variation M r) (W : Variation N r)

private theorem transports_transition {x i j : X} (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    Transports (V.Q i) (V.markedGroup i x) (V.Q j) (V.markedGroup j x) :=
  ⟨V.transition hj hi, V.transition_integral hj hi, V.isometry j i x hj hi,
    (V.transition hj hi).maps_group (V.compatibility j i x hj hi)⟩

/-- At each point, in some markings, an integral isometry identifies
the two point groups. No common choice of marking is needed. -/
def PointwiseCompatible (f : X → Y) : Prop :=
  ∀ x, ∃ i j, x ∈ V.patch i ∧ f x ∈ W.patch j ∧ ∃ e : RationalChange r, e.integral ∧
    (∀ v u, pairing (W.Q j) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q i) v u) ∧
    e.act '' V.markedGroup i x = W.markedGroup j (f x)

variable {f : X → Y}

/-- Compatibility of polarized Hodge structures implies compatibility
of their point groups. -/
theorem pointwiseCompatible_of_pieces (hw : V.weight = W.weight)
    (h : ∀ x, ∃ i j, x ∈ V.patch i ∧ f x ∈ W.patch j ∧ ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing (W.Q j) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q i) v u) ∧
      ∀ p, e.l.mulVec '' piece V.label (V.H i x) p = piece W.label (W.H j (f x)) p) :
    V.PointwiseCompatible W f := by
  intro x
  obtain ⟨i, j, hi, hj, e, he, hQ, hp⟩ := h x
  refine ⟨i, j, hi, hj, e, he, hQ, ?_⟩
  unfold markedGroup
  rw [hw]
  exact e.pointGroup_eq hp

private theorem transports_of_compatible (h : V.PointwiseCompatible W f)
    {x i : X} {j : Y} (hi : x ∈ V.patch i) (hj : f x ∈ W.patch j) :
    Transports (V.Q i) (V.markedGroup i x) (W.Q j) (W.markedGroup j (f x)) ∧
    Transports (W.Q j) (W.markedGroup j (f x)) (V.Q i) (V.markedGroup i x) := by
  obtain ⟨i', j', hi', hj', e, he, hQ, hG⟩ := h x
  obtain ⟨h₁, h₂⟩ := transports_both he hQ hG
  exact ⟨(V.transports_transition hi hi').trans (h₁.trans (W.transports_transition hj' hj)),
    (W.transports_transition hj hj').trans (h₂.trans (V.transports_transition hi' hi))⟩

/-- The pullback equality holds in any reference markings. -/
theorem transported_eq_preimage (h : V.PointwiseCompatible W f)
    {x i : X} {j : Y} (hi : x ∈ V.patch i) (hj : f x ∈ W.patch j) :
    V.transported i (V.markedGroup i x) = f ⁻¹' W.transported j (W.markedGroup j (f x)) := by
  obtain ⟨hx, hx'⟩ := V.transports_of_compatible W h hi hj
  ext y
  obtain ⟨hy, hy'⟩ := V.transports_of_compatible W h (V.covers y) (W.covers (f y))
  rw [mem_preimage, V.mem_transported_iff (V.covers y), W.mem_transported_iff (W.covers (f y))]
  exact ⟨fun h => (hy'.trans h).trans hx, fun h => (hy.trans h).trans hx'⟩

theorem closedTransported_of_pullback (hf : Continuous f) (h : V.PointwiseCompatible W f)
    (hW : W.ClosedTransported) : V.ClosedTransported := by
  intro i x hx
  rw [V.transported_eq_preimage W h hx (W.covers (f x))]
  exact (hW (f x) (f x) (W.covers (f x))).preimage hf

theorem closedTransported_of_compact_curve (hs : M.SmoothOfDim 1)
    (hc : AnalyticCover M univ) (hk : M.ClassicallyCompact) : V.ClosedTransported :=
  fun _ _ hx =>
    ProjectiveModel.PlotAnalyticSet.isClosed_of_compact_curve (V.analytic_transported hx) hs hc hk

/-- An extension to a compact smooth curve suffices. The map need
only be Zariski continuous for the pullback argument. -/
theorem closedTransported_of_compactification (hf : Continuous f) (h : V.PointwiseCompatible W f)
    (hs : N.SmoothOfDim 1) (hc : AnalyticCover N univ) (hk : N.ClassicallyCompact) :
    V.ClosedTransported :=
  V.closedTransported_of_pullback W hf h (W.closedTransported_of_compact_curve hs hc hk)

end ZilberPink.Coordinates.Variation
