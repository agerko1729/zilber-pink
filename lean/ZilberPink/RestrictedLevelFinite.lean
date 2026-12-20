import ZilberPink.RestrictedLevelDominant
import ZilberPink.SurjectiveLift
import ZilberPink.AffinePrincipalImmersion

/-!
# Connected principal level on a finite covering of an open subset
-/

namespace ZilberPink.Coordinates.Variation

open Function Set
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r) (l : ℕ)

theorem pullback_connectedPrincipalGroup {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hd : DenseRange f) (t : A.X) :
    (V.pullback hf).connectedPrincipalGroup A.smooth t l = V.connectedPrincipalGroup B.smooth (f t) l := by
  ext e
  rw [mem_connectedPrincipalGroup,mem_connectedPrincipalGroup,V.pullback_genericGroup hf B.smooth A.smooth hd t]

/-- The regular dominant map factors through a nonempty Zariski open.
Over that open it is a surjective finite-sheeted topological covering. -/
theorem exists_finite_open_connectedLevel [NeZero l] :
    ∃ (P : SmoothPiece B (whole B.X)) (C : ModelObj) (f : C.X → P.B.X)
      (hf : C.M.RegularInCharts P.B.M f),
        Surjective f ∧ IsCoveringMap hf.onPoints ∧ (∀ y, (f ⁻¹' {y}).Finite) ∧
        DenseRange (P.val ∘ f) ∧ sdim (whole C.X) = sdim (whole B.X) ∧
        ∀ t, (V.pullback (P.regular.comp hf)).monodromyGroup t ≤
          (V.pullback (P.regular.comp hf)).connectedPrincipalGroup C.smooth t l := by
  obtain ⟨D,f,hf,hd,hg⟩ := V.exists_dominant_connectedLevel B.smooth l
  obtain ⟨S⟩ := hf.exists_multisection hd
  have hp : DenseRange S.piece.val := dense_iff_closure_eq.mpr S.piece.closure_range
  have h : DenseRange (f ∘ S.g) := hp.comp S.onto_finite.1.denseRange S.piece.regular.continuous
  have he : sdim (whole S.C.X) = sdim (whole S.piece.B.X) := by
    rw [← S.map.sdim_imageClosure_of_finite_fibers S.onto_finite.2,
      S.map.imageClosure_whole S.onto_finite.1.denseRange]
    rfl
  have he' : sdim (whole S.piece.B.X) = sdim (whole B.X) := by
    rw [← S.piece.regular.sdim_imageClosure_eq_of_injOn _ S.piece.embedding.injective.injOn,
      S.piece.regular.imageClosure_whole hp]
  refine ⟨S.piece,S.C,cutMap S.image,S.map,S.onto_finite.1,S.cover,S.onto_finite.2,h,he.trans he',?_⟩
  intro t
  change ((V.pullback hf).pullback S.regular).monodromyGroup t ≤
    (V.pullback (hf.comp S.regular)).connectedPrincipalGroup S.C.smooth t l
  rw [V.pullback_connectedPrincipalGroup l (hf.comp S.regular) h t]
  have ht := hg (S.g t)
  rw [V.pullback_connectedPrincipalGroup l hf hd (S.g t)] at ht
  exact ((V.pullback hf).pullback_monodromyGroup_le S.regular t).trans ht

end
end ZilberPink.Coordinates.Variation
