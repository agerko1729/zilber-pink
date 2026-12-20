import ZilberPink.BKUAnchorProjection
import ZilberPink.UFFiberDimension
import ZilberPink.OwnEnvelopeDrops

/-!
# Defects above a point on an equivariant map of stable bases
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

variable {A B : ModelObj} {r s : ℕ} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (he : ∀ σ t, f (ha.act σ t) = hb.act σ (f t))
    {W : Variation A.M r} {V : Variation B.M s} (h : W.LocalHodgeRepresentation (V.pullback hf))
    {C : Set A.X} {t : B.X} {Z : Subvariety A.X}

theorem image_point (hz : (Z : Set A.X) ⊆ f ⁻¹' {t}) : hf.imageClosure Z = ZilberPink.point t := by
  apply le_antisymm
  · exact closure_minimal (image_subset_iff.mpr hz) (isClosed_singleton (x:=t))
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  exact singleton_subset_iff.mpr (subset_closure ⟨x,hx,hz hx⟩)

include he h in
/-- The defect of an arithmetic competitor over the envelope of the
reference point is at least the defect of each component over that
point plus the point's own excess. -/
theorem fiber_bound {T : Subvariety A.X}
    (hd : Chow.DefinedOverAlgebraics A.M.chow (T : Set A.X))
    (ht : (T : Set A.X) ⊆ f ⁻¹' (hb.envelope (ZilberPink.point t) : Set B.X))
    (hz : Z ∈ maximalMembers (inside (fiberIn f T t))) :
    W.data.e Z + excess hb V t ≤ W.data.e T ∧ sdim T ≤ sdim Z + sdim (hb.envelope (ZilberPink.point t)) := by
  have hy : hf.imageClosure T ≤ hb.envelope (ZilberPink.point t) :=
    closure_minimal (image_subset_iff.mpr ht) (hb.envelope _).isClosed
  have hY := (sdim_strictMono B.smooth.1).monotone hy
  have hd' := hf.fiber_dim hz
  have hm := W.domain_mono (ha.envelope_le hd (show Z ≤ T from fun _ hx => (hz.1 hx).1))
  have heq := image_point (A:=A) (B:=B) hf (Z:=Z) (t:=t) (fun _ hx => (hz.1 hx).2)
  have hg := V.envelopeGain_le_source hb ha hf he h heq.le
  unfold Variation.envelopeGain at hg
  rw [V.domain_point] at hg
  unfold excess
  simp only [Variation.source_defect_sdim]
  omega

include he h in
/-- If equality holds for a fiber optimum, the only possible
competitor of this defect is its arithmetic envelope. -/
theorem competitor {T : Subvariety A.X}
    (hz : Z ∈ optima W.data.e (inside (C ∩ f ⁻¹' {t})))
    (ht : T ∈ A.M.arithmeticInside (C ∩ f ⁻¹' (hb.envelope (ZilberPink.point t) : Set B.X)))
    (hle : Z ≤ T) :
    W.data.e Z + excess hb V t ≤ W.data.e T ∧
      (W.data.e T ≤ W.data.e Z + excess hb V t →
        Z ∈ maximalMembers (inside (fiberIn f T t)) ∧
        sdim T = sdim Z + sdim (hb.envelope (ZilberPink.point t)) ∧ T = ha.envelope Z) := by
  letI := A.M.noetherian
  obtain ⟨P,hp,hzP⟩ := exists_maximal_inside (hf.closed_fiberIn T t)
    (show Z ∈ inside (fiberIn f T t) from fun _ hx => ⟨hle hx,(hz.1 hx).2⟩)
  obtain ⟨he',hd⟩ := fiber_bound ha hb hf he h ht.2 (fun _ hx => (ht.1 hx).2) hp
  rcases hzP.eq_or_lt with rfl | hlt
  · refine ⟨he',fun _ => ?_⟩
    have hdim := hf.dimension_gain_envelope ha hb he Z
    rw [image_point (A:=A) (B:=B) hf (Z:=Z) (t:=t) (fun _ hx => (hz.1 hx).2),B.point_dim] at hdim
    have hm := ha.envelope_le ht.2 hle
    have hs := (sdim_strictMono A.smooth.1).monotone hm
    refine ⟨hp,by omega,?_⟩
    by_contra hn
    have hlt' := sdim_strictMono A.smooth.1 (lt_of_le_of_ne hm (Ne.symm hn))
    omega
  have h' := hz.2 P (fun _ hx => ⟨(ht.1 (hp.1 hx).1).1,(hp.1 hx).2⟩) hlt
  exact ⟨by omega,fun hn => by omega⟩

end
end ZilberPink.Coordinates.RelativeExcess
