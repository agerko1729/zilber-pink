import ZilberPink.MRConjugation
import ZilberPink.MQSubquotient

/-!
# Lifting monodromy Lie elements inside the loop span

The rational subspace of lifts carries the quotient
action on the moving adjoint. Equivariance of the
quotient follows from the joint normalization.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s t : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X}
    {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)

noncomputable def loopLifts (V : Variation M r) (W : Variation M s) (z : X) (F : Mat r →ₗ[ℂ] Mat s) :
    Submodule ℂ (Mat r) := V.loopSpan z ⊓ (lieSpace (W.rational_algebraicMonodromy z)).comap F

include h

theorem LoopMap.lifts_rational : RationalSpace (V.loopLifts W z F) := by
  intro σ T ht
  have he := h.rational σ ht.1
  refine ⟨he.1, ?_⟩
  change F (T.map σ) ∈ lie (W.algebraicMonodromy z)
  rw [he.2]
  exact (W.rational_algebraicMonodromy z).map_mem_lie σ ht.2

theorem LoopMap.image_lifts : (V.loopLifts W z F).map F = lieSpace (W.rational_algebraicMonodromy z) := by
  ext T
  constructor
  · rintro ⟨A, ha, rfl⟩
    exact ha.2
  intro ht
  obtain ⟨A, ha, rfl⟩ := h.onto.ge (W.lie_le_loopSpan z ht)
  exact ⟨A, ⟨ha, ht⟩, rfl⟩

variable [IrreducibleSpace X] (hs : M.Smooth) (hw : V.weight = W.weight)

include hs in
theorem LoopMap.exists_adjoint {K : IntegralEmbedding (s*s) t} (he : K.space = W.monodromySpace z) :
    ∃ P : RationalSubquotient (r*r) t, ∀ A B, block A B ∈ (V.directSum W hw).genericGroup z →
      B ∈ W.genericGroup z → P.Intertwines (action A) (K.Ad B) := by
  obtain ⟨P, hP⟩ := K.exists_adjoint_subquotient h.lifts_rational F (fun σ _ ht => (h.rational σ ht.1).2)
    (by rw [h.image_lifts]; exact he)
  refine ⟨P, fun A B hab hb => hP A B fun T ht => ?_⟩
  obtain ⟨hm, hf⟩ := h.equivariant hw hs hab ht.1
  refine ⟨⟨hm, ?_⟩, hf⟩
  change F (A * T * A⁻¹) ∈ lie (W.algebraicMonodromy z)
  rw [hf]
  exact ((W.rational_algebraicMonodromy z).groupNormalizer_le (W.normalMonodromy_smooth hs z hb)).2 _ ht.2

end ZilberPink.Coordinates.Variation
