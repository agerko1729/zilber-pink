import ZilberPink.AVTrace
import ZilberPink.EASaturation

/-!
# The orthogonal complement subvariation

For flat markings with one common polarization matrix, two nested
subsystems admit an integral subsystem spanning the relative
orthogonal complement. The splitting is asserted on the complex
spaces. Each constituent lattice is saturated separately.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Set

variable {X : Type} [TopologicalSpace X] {n r s t u : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {E : IntegralEmbedding r s} {F : IntegralEmbedding r t}
    (D : V.Subsystem E) (B : V.Subsystem F) (z : X) (hQ : ∀ i, V.Q i = V.Q z)

include D B hQ in
theorem orthogonal_invariant {i j x : X} (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    MapsTo (V.transition hi hj).l.mulVec (E.relativeOrthogonal F (V.Q z))
      (E.relativeOrthogonal F (V.Q z)) := by
  refine E.maps_relativeOrthogonal F _ (B.invariant _ _ _ hi hj) ?_ ?_
  · intro y hy
    refine ⟨(V.transition hj hi).l.mulVec y, D.invariant _ _ _ hj hi hy, ?_⟩
    change (V.transition hi hj).l.mulVec ((V.transition hi hj).v.mulVec y) = y
    rw [Matrix.mulVec_mulVec, RationalChange.lv, Matrix.one_mulVec]
  · have h := V.isometry i j x hi hj
    rw [hQ i, hQ j] at h
    exact h

include D hQ in
theorem orthogonal_projection : ∃ P : MTQuotient r s,
    P.q * E.A = 1 ∧ E.relativeOrthogonal F (V.Q z) = F.space ⊓ P.q.mulVecLin.ker ∧
      ∀ i x, x ∈ V.patch i → P.Compatible 0 V.label (V.H i x) D.label (D.H i x) := by
  have hz := V.covers z
  obtain ⟨P,hs,hp⟩ := E.exists_projection (D.weight ▸ V.polarized z z hz) (D.basis z z hz)
    (D.compatible z z hz)
  refine ⟨P, hs ▸ P.right_inv, E.relativeOrthogonal_eq F _ (D.polarized hz).form_unit hp, ?_⟩
  intro i x hi
  apply MTQuotient.compatible_of_adjoint (D.weight ▸ V.polarized i x hi)
    (D.polarized hi) (D.compatible i x hi)
  rw [hQ i]
  exact hp

include D B hQ in
theorem exists_complement (hle : E.space ≤ F.space) :
    ∃ (u : ℕ) (K : IntegralEmbedding r u), K.space = E.relativeOrthogonal F (V.Q z) ∧
      Disjoint E.space K.space ∧ E.space ⊔ K.space = F.space ∧ Nonempty (V.Subsystem K) := by
  classical
  obtain ⟨P, hp, hP, hc⟩ := D.orthogonal_projection (F := F) z hQ
  obtain ⟨u,A,L,hL,hU⟩ := exists_integral_embedding _ (E.rational_relativeOrthogonal F (V.Q z))
  let K : IntegralEmbedding r u := ⟨A,L,hL⟩
  change K.space = E.relativeOrthogonal F (V.Q z) at hU
  have he : K.space = F.space ⊓ P.q.mulVecLin.ker := hU.trans hP
  have hsplit := E.projection_split F hp hle
  rw [← he] at hsplit
  refine ⟨u, K, hU, hsplit.1, hsplit.2, ?_⟩
  have ht (i x : X) (hi : x ∈ V.patch i) (w : ℂ) (hw : w ≠ 0) :
      MapsTo (torusOperator 0 V.label (V.H i x) w).mulVec K.space K.space := by
    rw [he]
    rintro v ⟨hf,hk⟩
    constructor
    · obtain ⟨y,rfl⟩ := hf
      change (torusOperator 0 V.label (V.H i x) w).mulVec (F.A.mulVec y) ∈ F.space
      rw [Matrix.mulVec_mulVec, ← B.compatible i x hi w hw, ← Matrix.mulVec_mulVec]
      exact F.mem_space _
    · change P.q.mulVec v = 0 at hk
      change P.q.mulVec ((torusOperator 0 V.label (V.H i x) w).mulVec v) = 0
      rw [Matrix.mulVec_mulVec, hc i x hi w hw, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
  have htrace (i x : X) (hi : x ∈ V.patch i) (b : Fin u → ℤ) (C : Mat u)
      (h : K.Compatible V.label (V.H i x) b C) (w : ℂ) (hw : w ≠ 0) :
      (torusOperator 0 b C w).trace =
        (∑ j, (w / star w) ^ B.label j) - (∑ j, (w / star w) ^ D.label j) := by
    have hh := E.trace_sum F K hle hp he (D.compatible i x hi w hw) (B.compatible i x hi w hw) (h w hw)
    rw [trace_torus_zero B.label (B.basis _ _ hi), trace_torus_zero D.label (D.basis _ _ hi)] at hh
    rw [hh, add_sub_cancel_left]
  have hz := V.covers z
  obtain ⟨a,C,hC,hc'⟩ := K.exists_frame (V.polarized _ _ hz).basis (ht _ _ hz)
  have hh (i x : X) : ∃ C' : Mat u, x ∈ V.patch i → C'.det ≠ 0 ∧ K.Compatible V.label (V.H i x) a C' := by
    by_cases hi : x ∈ V.patch i
    · have hH := (V.polarized i x hi).basis
      obtain ⟨b,H,hb,he'⟩ := K.exists_frame hH (ht _ _ hi)
      obtain ⟨S,hS⟩ := K.frame_of_trace hH hC hb he' (fun w hw =>
        (htrace z z hz a C hc' w hw).trans (htrace i x hi b H he' w hw).symm)
      exact ⟨S,fun _ => hS⟩
    · exact ⟨0,fun hx => (hi hx).elim⟩
  choose H hH using hh
  refine ⟨⟨D.weight, a, H, fun i x hi => (hH i x hi).1, fun i x hi => (hH i x hi).2, ?_⟩⟩
  intro i j x hi hj
  rw [hU]
  exact D.orthogonal_invariant B z hQ hi hj

end ZilberPink.Coordinates.Variation.Subsystem
