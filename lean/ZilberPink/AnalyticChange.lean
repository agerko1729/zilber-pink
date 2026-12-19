import ZilberPink.AnalyticLocalRing

/-!
# Pullback of analytic sections by a homeomorphism preserving scalar germs
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace AnalyticFunctions

variable {B C : TopCat.{0}} (H : AnalyticFunctions B) (K : AnalyticFunctions C) (e : B ≃ₜ C)

def PreservesGerms : Prop := ∀ x v, K.test (e x) v ↔ H.test x (v ∘ e)

variable {H K e} (h : H.PreservesGerms K e)

include h in
theorem PreservesGerms.symm : K.PreservesGerms H e.symm := by
  intro y v
  have hv : (v ∘ e.symm) ∘ e = v := by funext x; simp
  simpa only [e.apply_symm_apply,hv] using (h (e.symm y) (v ∘ e.symm)).symm

def PreservesGerms.sections {U : Opens C} {W : Opens B} (he : ∀ x ∈ W, e x ∈ U) :
    K.sections U →+* H.sections W where
  toFun f := ⟨fun x => f.1 ⟨e x.1,he x.1 x.2⟩, by
    intro x
    obtain ⟨v,hv,ha⟩ := f.2 ⟨e x.1,he x.1 x.2⟩
    exact ⟨v ∘ e,(h x.1 v).mp hv,((e.continuous.tendsto x.val).eventually ha).mono
      fun y hy hyW => hy (he y hyW)⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def PreservesGerms.sectionsEquiv {U : Opens C} {W : Opens B} (he : ∀ x, x ∈ W ↔ e x ∈ U) :
    K.sections U ≃+* H.sections W where
  toFun := h.sections fun x hx => (he x).mp hx
  invFun := h.symm.sections fun y hy => (he _).mpr (by rwa [e.apply_symm_apply])
  left_inv f := by
    apply Subtype.ext
    funext y
    apply congrArg f.1
    exact Subtype.ext (e.apply_symm_apply y.val)
  right_inv f := by
    apply Subtype.ext
    funext x
    apply congrArg f.1
    exact Subtype.ext (e.symm_apply_apply x.val)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end AnalyticFunctions
end
end ZilberPink.Coordinates
