import ZilberPink.LocalInertiaCriterion
import ZilberPink.LocalInertiaExtension

/-!
# An integral extension with proper period maps

For torsion-free monodromy the variation extends over
the entire finite local monodromy locus. All its period
maps at domain levels are proper there.
-/

namespace ZilberPink.Coordinates

open Set Filter

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U B : Set X} {ho : IsOpen U} {hb : IsOpen B}

theorem ProjectiveModel.CoordinateBoundary.mono (h : M.CoordinateBoundary U) (hu : U ⊆ B) :
    M.CoordinateBoundary B := by
  intro x hx
  obtain ⟨d,L,hL⟩ := h x (fun hx' => hx (hu hx'))
  exact ⟨d,L,hL.mono fun _ ht hi => hu (ht hi)⟩

namespace Variation

theorem FiniteMonodromyAt.restrict {W : Variation (M.restrictOpen hb) r} {x : X}
    (h : W.FiniteMonodromyAt x) (hu : U ⊆ B) :
    (W.pullback (M.regular_inclusionOpen ho hb hu)).FiniteMonodromyAt x := by
  let hf := M.regular_inclusionOpen ho hb hu
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,fun y hy => ?_⟩
  obtain ⟨K,hK,h⟩ := h (Set.inclusion hu y) hy
  refine ⟨K,hK,fun γ hγ => ?_⟩
  rw [W.pullback_transportChange hf γ]
  exact h (hf.onPath γ) hγ

variable [IrreducibleSpace X] [IrreducibleSpace U] (V : Variation (M.restrictOpen ho) r) (ht : M.Smooth)
    (hk : M.ClassicallyCompact) (hc : M.CoordinateBoundary U)

include ht hk hc

theorem exists_proper_variation_extension (z : U) (hfree : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) :
    let B := {x | V.FiniteMonodromyAt x}
    ∃ (hB : IsOpen B) (hu : U ⊆ B) (_ : IrreducibleSpace B) (W : Variation (M.restrictOpen hB) r),
      W.pullback (M.regular_inclusionOpen ho hB hu) = V ∧
      ∀ (w : B) (Γ : Subgroup (RationalChange r)) (hΓ : W.monodromyGroup w ≤ Γ),
        W.DomainLevel (M.smooth_restrictOpen hB ht) w Γ → IsProperMap (W.hodgePeriodMap hΓ (M.smooth_restrictOpen hB ht)) := by
  intro B
  obtain ⟨hB,hu,W,hW⟩ := V.extends_on_period_domain ht z hfree hk hc
  letI : Nonempty B := ⟨Set.inclusion hu z⟩
  letI : IrreducibleSpace B := hB.isOpenEmbedding_subtypeVal.irreducibleSpace
  refine ⟨hB,hu,inferInstance,W,hW,fun w Γ hΓ hl => ?_⟩
  apply (W.proper_iff_infinite_monodromy (M.smooth_restrictOpen hB ht) hΓ hl hk (hc.mono hu)).mpr
  intro x hx he
  have hm := he.restrict (ho := ho) hu
  rw [hW] at hm
  exact hx hm

end Variation
end ZilberPink.Coordinates
