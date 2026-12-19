import ZilberPink.ABZDefined
import ZilberPink.ABZExceptional

/-!
# Dimension after spreading the parameters of a family

For an equivariant regular map the image closure commutes
with arithmetic envelopes. The increase in dimension of the
source is at least the increase for the image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}

namespace StableOverAlgebraics

theorem defined_of_mapsTo (h : M.StableOverAlgebraics) {S : Set X} (hc : IsClosed S)
    (hi : ∀ σ, MapsTo (h.act σ) S S) : Chow.DefinedOverAlgebraics M.chow S := by
  apply (h.definedOverAlgebraics_iff_invariant hc).mpr
  intro σ
  refine Subset.antisymm (mapsTo_iff_image_subset.mp (hi σ)) fun x hx => ?_
  have hm := hi σ.symm hx
  rw [h.act_symm] at hm
  exact ⟨_,hm,(h.act σ).apply_symm_apply x⟩

theorem mapsTo_compl (h : M.StableOverAlgebraics) {S : Set X} (hi : ∀ σ, MapsTo (h.act σ) S S)
    (σ : ArithmeticAut) : MapsTo (h.act σ) Sᶜ Sᶜ := by
  intro x hx hy
  have ht := hi σ.symm hy
  rw [h.act_symm,(h.act σ).symm_apply_apply] at ht
  exact hx ht

theorem mapsTo_envelope (h : M.StableOverAlgebraics) (Y : Subvariety X) (σ : ArithmeticAut) :
    MapsTo (h.act σ) (h.envelope Y : Set X) (h.envelope Y : Set X) :=
  mapsTo_iff_image_subset.mpr (h.image_arithmeticClosure _ σ).subset

end StableOverAlgebraics

namespace RegularInCharts

variable {f : X → T} (hf : M.RegularInCharts N f) (hm : M.StableOverAlgebraics)
    (hn : N.StableOverAlgebraics) (he : ∀ σ x, f (hm.act σ x) = hn.act σ (f x))
    (Z : Subvariety X)

include he in
theorem imageClosure_envelope : hf.imageClosure (hm.envelope Z) = hn.envelope (hf.imageClosure Z) := by
  let A := hn.envelope (hf.imageClosure Z)
  have hA : Chow.DefinedOverAlgebraics M.chow (f ⁻¹' (A : Set T)) := by
    apply hm.defined_of_mapsTo (A.isClosed.preimage hf.continuous)
    intro σ x hx
    change f (hm.act σ x) ∈ (A : Set T)
    rw [he]
    exact hn.mapsTo_envelope _ σ hx
  have hsub : (Z : Set X) ⊆ f ⁻¹' (A : Set T) :=
    fun _ hx => hn.le_envelope _ (subset_closure (mem_image_of_mem f hx))
  refine le_antisymm ?_ ?_
  · exact closure_minimal (image_subset_iff.mpr (M.arithmeticClosure_minimal hA hsub)) A.isClosed
  apply hn.envelope_le (hf.imageClosure_defined hm hn he (hm.envelope_defined Z))
  exact closure_mono (image_mono (hm.le_envelope Z))

include he in
theorem dimension_gain_envelope [IrreducibleSpace X] :
    sdim (hn.envelope (hf.imageClosure Z)) - sdim (hf.imageClosure Z) ≤
      sdim (hm.envelope Z) - sdim Z := by
  let Y := hm.envelope Z
  have hd := hf.exceptional_defined hm hn he (hm.envelope_defined Z)
  have hh : ¬ (Z : Set X) ⊆ hf.exceptional Y := fun hi =>
    (hf.exceptional_lt Y).not_ge (M.arithmeticClosure_minimal hd hi)
  have hl := hf.liftsDimensions_of_not_subset Y Z (hm.le_envelope Z) hh
  obtain ⟨A,_,ha,_,hb⟩ := hl (hf.imageClosure Y) (closure_mono (image_mono (hm.le_envelope Z))) le_rfl
  rw [← hf.imageClosure_envelope hm hn he Z]
  exact hb.trans (sub_le_sub_right ((sdim_strictMono (M.height_lt_top _)).monotone ha) _)

end RegularInCharts
end ZilberPink.Coordinates.ProjectiveModel
