import ZilberPink.BKUAnchorKernelGraph
import ZilberPink.BKUAnchorKernelLie
import ZilberPink.MTDirectProjection

/-!
# Bounding the joint Lie kernel by the normalizer at an anchor

The Hodge structures at the comparison point intertwine on a
rational space containing the left projector at the center.
Consequently the right kernel acts on the left by normalizers
of the central Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge HodgeSum
noncomputable section

variable {B : ModelObj} {r : ℕ} (U V : Variation B.M r) (hw : U.weight = V.weight) {z q : B.X}

private theorem double_torus (h : q ∈ U.patch z) {t : ℂ} (ht : t ≠ 0) :
    torusOperator U.endomorphisms.endomorphisms.weight U.endomorphisms.endomorphisms.label
      (U.endomorphisms.endomorphisms.H z q) t =
      action (action (torusOperator U.weight U.label (U.H z q) t)) := by
  rw [U.endomorphisms.endomorphisms_torusOperator h ht,U.endomorphisms_torusOperator h ht]

theorem anchor_kernel (hq : q ∈ (U.directSum V hw).patch z)
    {R : Submodule ℂ (Vec ((r*r)*(r*r)))} {e : RationalChange ((r*r)*(r*r))}
    (hr : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ R → σ ∘ v ∈ R)
    (hv : U.gradingVector z ∈ R)
    (hg : ∀ v ∈ R, ∀ t : ℂ,
      (torusOperator U.endomorphisms.endomorphisms.weight U.endomorphisms.endomorphisms.label
        (U.endomorphisms.endomorphisms.H z q) t).mulVec v ∈ R ∧
      e.l.mulVec ((torusOperator U.endomorphisms.endomorphisms.weight U.endomorphisms.endomorphisms.label
        (U.endomorphisms.endomorphisms.H z q) t).mulVec v) =
      (torusOperator V.endomorphisms.endomorphisms.weight V.endomorphisms.endomorphisms.label
        (V.endomorphisms.endomorphisms.H z q) t).mulVec (e.l.mulVec v))
    {X : Mat (r+r)} (hX : X ∈ (U.directSum V hw).chartLieSpace hq) (h₀ : (projRight r r).l X = 0) :
    (projLeft r r).l X ∈ lieSpace (rational_normalizer (GradingLie.rational_lie (U.markedGroup_rational (U.covers z)))) := by
  let W := U.directSum V hw
  let G := W.markedGroup z q
  have hG : RationalGroup G := W.markedGroup_rational hq
  have hB := (W.polarized z q hq).basis
  let P := projLeft r r
  let Q := projRight r r
  have hp := U.directSum_compatible_left V hw hq
  have hk := U.directSum_compatible_right V hw hq
  have hP : RegularHom G P.l := P.regularHom fun _ ht => hp.respects_pointGroup hB ht
  have hQ : RegularHom G Q.l := Q.regularHom fun _ ht => hk.respects_pointGroup hB ht
  obtain ⟨L,hL,hl⟩ := AnchorSpread.exists_end_end hG hP
  obtain ⟨K,hK,he⟩ := AnchorSpread.exists_end_end hG hQ
  have ht : ∀ T ∈ hodgeTorus W.weight W.label (W.H z q), ∀ v ∈ R,
      (L T).mulVec v ∈ R ∧ e.l.mulVec ((L T).mulVec v) = (K T).mulVec (e.l.mulVec v) := by
    intro T hT v hv'
    have hm : T ∈ G := torus_le_pointGroup _ _ _ hT
    obtain ⟨t,ht,hh⟩ := hT
    have ht' := (torusOperator_iff W.weight W.label (W.H z q) hB t T).mpr hh
    have hl' : P.l T = torusOperator U.weight U.label (U.H z q) t :=
      (congrArg P.l ht').trans (hp.l_torusOperator ht)
    have hk' : Q.l T = torusOperator V.weight V.label (V.H z q) t := by
      rw [←hw]
      exact (congrArg Q.l ht').trans (hk.l_torusOperator ht)
    rw [hl T hm,he T hm,hl',hk',← double_torus U hq.1 ht,← double_torus V hq.2 ht]
    exact hg v hv' t
  have hm : MapsTo P.l {T ∈ G | Q.l T = 1} (normalizer (U.pointLieSpace z)) := by
    rintro T ⟨hT,h₁⟩
    have hh := AnchorSpread.intertwines hB hL hK hr ht hT hv
    rw [hl T hT,he T hT,h₁,action_one,action_one,Matrix.one_mulVec] at hh
    apply U.normalizes_of_gradingVector_fixed z (hP.det_ne hG hT)
    have hi (v : Vec ((r*r)*(r*r))) : e.v.mulVec (e.l.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec,e.vl,Matrix.one_mulVec]
    simpa only [hi] using congrArg e.v.mulVec hh
  exact MTQuotient.maps_lie_of_mapsTo hm (AnchorSpread.mem_lie_kernel hG hQ hX h₀)

end
end ZilberPink.Coordinates.Variation
