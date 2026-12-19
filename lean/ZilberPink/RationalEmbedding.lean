import ZilberPink.DomainEmbedding

/-!
# Local embeddings at rational level

Transport the coordinates from an integral presentation.
The holomorphic tests and the chosen group identifications
are preserved by the change of lattice.
-/

namespace ZilberPink.Coordinates

open Set Filter DomainQuotient
open scoped Topology

variable {r k : ℕ}

namespace DomainQuotient.Identification

variable {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {Γ Γ' : Subgroup (RationalChange r)}
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}
    {E : Identification Γ D Γ' D'} {e : RationalChange r} {x : DomainQuotient Γ D}

noncomputable def ActsBy.pullbackChart (h : E.ActsBy e) (L : EmbeddingChart (E.homeo x) k) :
    EmbeddingChart x k where
  coord := L.coord ∘ E.homeo
  recover := E.homeo.symm ∘ L.recover
  region := E.homeo ⁻¹' L.region
  isOpen := L.isOpen.preimage E.homeo.continuous
  mem := L.mem
  continuous y hy := (L.continuous _ hy).comp E.homeo.continuous.continuousAt
  continuous_recover := by
    have hsub : (L.coord ∘ E.homeo) '' (E.homeo ⁻¹' L.region) ⊆ L.coord '' L.region :=
      fun _ ⟨y, hy, he⟩ => ⟨E.homeo y, hy, he⟩
    exact E.homeo.symm.continuous.comp_continuousOn (L.continuous_recover.mono hsub)
  left_inv y hy := by
    simp only [Function.comp_apply, L.left_inv _ hy, E.homeo.symm_apply_apply]
  holomorphic y hy := h.pullback (fun _ _ => mem_univ _) rfl (L.holomorphic _ hy)
  factors y hy A v hv := by
    let B := E.homeo.symm ⁻¹' A
    have hv' : Holomorphic B (E.homeo y) (v ∘ E.homeo.symm) :=
      h.symm.pullback (fun _ h => h) (E.homeo.symm_apply_apply y) hv
    obtain ⟨f, hf, he⟩ := L.factors (E.homeo y) hy B _ hv'
    refine ⟨f, hf, ?_⟩
    filter_upwards [(E.homeo.continuous.tendsto y).eventually he] with z hz hm
    have hh : E.homeo z ∈ B := by simpa only [B, mem_preimage, E.homeo.symm_apply_apply] using hm
    simpa only [Function.comp_apply, E.homeo.symm_apply_apply] using hz hh

end DomainQuotient.Identification

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}

theorem exists_domainEmbeddingChart (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (x : DomainQuotient Γ (V.hodgeDomain z)) : ∃ k, Nonempty (EmbeddingChart x k) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  obtain ⟨k, ⟨L⟩⟩ := (P.lattice.variation hs).exists_hodgeEmbeddingChart hs
    P.isometry P.integral P.normalizes (P.identification.homeo x)
  exact ⟨k, ⟨P.acts.pullbackChart L⟩⟩

end Variation
end ZilberPink.Coordinates
