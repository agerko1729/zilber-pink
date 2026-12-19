import ZilberPink.LegendreDeltaInvariant
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

/-!
# Legendre periods in the level-one modular quotient
-/

namespace ZilberPink.Legendre.Modular

open Function Set Filter
open scoped Topology UpperHalfPlane MatrixGroups
noncomputable section

abbrev Space := Quotient (MulAction.orbitRel 𝒮ℒ ℍ)

def project (z : ℍ) : Space := Quotient.mk _ z

theorem continuous_project : Continuous project := continuous_quot_mk

theorem isOpenMap_project : IsOpenMap project := isOpenMap_quotient_mk'_mul

theorem project_eq {z w : ℍ} : project z = project w ↔ ∃ A : SL(2,ℤ), A • w = z := by
  rw [project,project,Quotient.eq]
  constructor
  · rintro ⟨⟨B,A,rfl⟩,he⟩
    exact ⟨A,he⟩
  rintro ⟨A,he⟩
  exact ⟨⟨_,A,rfl⟩,he⟩

theorem J_eq {z w : ℍ} (h : project z = project w) : Delta.J z = Delta.J w := by
  obtain ⟨A,rfl⟩ := project_eq.mp h
  exact Delta.modular_J.action A w

def classOf (z : ℂ) : Space := project (UpperHalfPlane.ofComplex z)

theorem continuousAt_classOf {z : ℂ} (hz : 0 < z.im) : ContinuousAt classOf z :=
  continuous_project.continuousAt.comp (UpperHalfPlane.ofComplex.continuousAt ⟨⟨z,hz⟩,mem_univ _,rfl⟩)

theorem classOf_neg_inv {z : ℂ} (hz : 0 < z.im) : classOf (-1/z) = classOf z := by
  let u : ℍ := ⟨z,hz⟩
  have he : ((ModularGroup.S • u : ℍ) : ℂ) = -1/z := by
    rw [UpperHalfPlane.modular_S_smul,UpperHalfPlane.coe_mk,inv_neg,neg_div,one_div]
  unfold classOf
  rw [← he,UpperHalfPlane.ofComplex_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact project_eq.mpr ⟨ModularGroup.S,rfl⟩

theorem classOf_add_one {z : ℂ} (hz : 0 < z.im) : classOf (z+1) = classOf z := by
  let u : ℍ := ⟨z,hz⟩
  have he : ((ModularGroup.T • u : ℍ) : ℂ) = z+1 := by
    rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd,Complex.ofReal_one,add_comm]
  unfold classOf
  rw [← he,UpperHalfPlane.ofComplex_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact project_eq.mpr ⟨ModularGroup.T,rfl⟩

theorem classOf_sub_one {z : ℂ} (hz : 0 < z.im) : classOf (z-1) = classOf z := by
  simpa only [sub_add_cancel] using (classOf_add_one (z := z-1) (by simpa using hz)).symm

end
end ZilberPink.Legendre.Modular
