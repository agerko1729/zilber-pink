import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.ABXInverse

/-!
# Dimension in a fiber generic over the algebraic numbers

An arbitrary proper exceptional set can be avoided by a conjugate
of the fiber. Equivariance transfers the dimension inequality back.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set
noncomputable section
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}

theorem StableOverAlgebraics.exists_outside (hm : M.StableOverAlgebraics) {Z : Subvariety X}
    {E : Set X} (he : IsClosed E) (hn : ¬ (hm.envelope Z : Set X) ⊆ E) :
    ∃ σ, ¬ (subvarietyAction (hm.act σ) Z : Set X) ⊆ E := by
  by_contra! h
  let A := ⋂ σ, hm.act σ ⁻¹' E
  have hc : IsClosed A := isClosed_iInter fun σ => he.preimage (hm.act σ).continuous
  have ha : Chow.DefinedOverAlgebraics M.chow A := by
    apply hm.defined_of_mapsTo hc
    intro σ x hx
    refine mem_iInter.mpr fun τ => ?_
    have ht : hm.act (σ.trans τ) x ∈ E := mem_iInter.mp hx _
    rw [hm.act_trans] at ht
    exact ht
  have hz : (Z : Set X) ⊆ A := fun x hx => mem_iInter.mpr fun σ => h σ ⟨x,hx,rfl⟩
  refine hn fun x hx => ?_
  have ht : hm.act AlgEquiv.refl x ∈ E := mem_iInter.mp (M.arithmeticClosure_minimal ha hz hx) _
  rwa [hm.act_refl] at ht

namespace RegularInCharts

variable {f : X → T} (hf : M.RegularInCharts N f) (hm : M.StableOverAlgebraics)
    (hn : N.StableOverAlgebraics) (he : ∀ σ x, f (hm.act σ x) = hn.act σ (f x))
    (Z : Subvariety X)

include he in
theorem dimension_gain_eq_of_fiber [IrreducibleSpace X]
    (hZ : ∀ x ∈ (hm.envelope Z : Set X), f x ∈ (hf.imageClosure Z : Set T) → x ∈ (Z : Set X)) :
    sdim (hm.envelope Z) - sdim Z =
      sdim (hn.envelope (hf.imageClosure Z)) - sdim (hf.imageClosure Z) := by
  refine le_antisymm ?_ (hf.dimension_gain_envelope hm hn he Z)
  let Y := hm.envelope Z
  obtain ⟨E,hE,heE,h⟩ := hf.exists_large_inverse_image Y
  obtain ⟨σ,hσ⟩ := hm.exists_outside hE heE.not_ge
  let s := hm.act σ
  let t := hn.act σ
  let Q := subvarietyAction s Z
  have hq : Q ≤ Y := by
    rintro _ ⟨u,hu,rfl⟩
    exact hm.mapsTo_envelope Z σ (hm.le_envelope Z hu)
  have hproj : hf.imageClosure Q = subvarietyAction t (hf.imageClosure Z) :=
    hf.imageClosure_action s t (fun x => (he σ x).symm) Z
  obtain ⟨W,hW,hY,hT,hd⟩ := h Q (hf.imageClosure Q) hq hσ le_rfl (closure_mono (image_mono hq))
  have hw : W ≤ Q := by
    intro y hy
    obtain ⟨x,rfl⟩ := s.surjective y
    have hx : x ∈ (Y : Set X) := by
      have hh := hm.mapsTo_envelope Z σ.symm (hY hy)
      change hm.act σ.symm (hm.act σ x) ∈ _ at hh
      rw [hm.act_symm,(hm.act σ).symm_apply_apply] at hh
      exact hh
    have ht := hT (subset_closure (mem_image_of_mem f hy))
    change f (hm.act σ x) ∈ (hf.imageClosure Q : Set T) at ht
    rw [hproj,he] at ht
    obtain ⟨v,hv,hv'⟩ := ht
    exact ⟨x,hZ x hx (t.injective hv' ▸ hv),rfl⟩
  rw [le_antisymm hw hW,hproj,sdim_subvarietyAction,show sdim Q = sdim Z from sdim_subvarietyAction s Z,
    show hf.imageClosure Y = _ from hf.imageClosure_envelope hm hn he Z] at hd
  unfold Y at hd
  omega

end RegularInCharts
end
end ZilberPink.Coordinates.ProjectiveModel
