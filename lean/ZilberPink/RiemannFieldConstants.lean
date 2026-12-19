import ZilberPink.RiemannArithmeticGalois
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The complex constants fixed by lifts of a Galois subgroup
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} (z : punctured P) (E : IntermediateField ℚ Kbar)

/-- Automorphisms of the pointed line lifting elements fixing the indicated field. -/
def fixingLifts : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | σ ∈ baseAut z ∧ ∃ g ∈ E.fixingSubgroup, Extends σ g}
  one_mem' := ⟨(baseAut z).one_mem,1,E.fixingSubgroup.one_mem,fun _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hs,g,hg,h⟩ ⟨ht,k,hk,h'⟩
    exact ⟨(baseAut z).mul_mem hs ht,g*k,E.fixingSubgroup.mul_mem hg hk,h.mul h'⟩
  inv_mem' := by
    rintro σ ⟨hs,g,hg,h⟩
    exact ⟨(baseAut z).inv_mem hs,g⁻¹,E.fixingSubgroup.inv_mem hg,h.inv⟩

def InField (v : ℂ) : Prop := ∃ t : Kbar, t ∈ E ∧ t.val = v

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val)
include hP hz

theorem mem_fixingLifts (σ : ArithmeticAut) : σ.toRingEquiv ∈ fixingLifts z E := by
  refine ⟨⟨σ.fix hz,fun y => ⟨fun h => ?_,fun h => ?_⟩⟩,1,E.fixingSubgroup.one_mem,?_⟩
  · change σ y ∈ P
    rwa [σ.fix (hP _ h)]
  · have e := ArithmeticAut.fix σ.symm (hP _ h)
    change σ.symm (σ y) = σ y at e
    rw [σ.symm_apply_apply] at e
    rwa [e]
  exact fun a => σ.fix (mem_algebraicClosure_iff.mp a.property)

theorem inField_of_fixed (hE : E.fixingSubgroup ≤ galoisGroup z)
    {v : ℂ} (h : ∀ σ ∈ fixingLifts z E, σ v = v) : InField E v := by
  have hv : IsAlgebraic ℚ v := algebraic_of_finite_orbit ((finite_singleton v).subset (by
    rintro _ ⟨σ,rfl⟩
    exact h _ (mem_fixingLifts z E hP hz σ)))
  let t : Kbar := ⟨v,mem_algebraicClosure_iff.mpr hv⟩
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  refine ⟨t,?_,rfl⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E,IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨σ,hσ⟩ := hE hg
  exact Subtype.ext ((hσ t).symm.trans (h σ.val ⟨σ.property,g,hg,hσ⟩))

end
end ZilberPink.RiemannCover
