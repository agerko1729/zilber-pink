import ZilberPink.BelyiFibers
import ZilberPink.YPLine
import ZilberPink.GOTransport

/-!
# Polynomial coverings of punctured line models
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Polynomial Belyi
noncomputable section

structure PolynomialCover (P Q : Finset ℂ) where
  poly : Polynomial ℚ
  pass : Pass poly (P : Set ℂ) (Q : Set ℂ)
  punctures : (P : Set ℂ) = value poly ⁻¹' (Q : Set ℂ)

namespace PolynomialCover

variable {P Q : Finset ℂ} (C : PolynomialCover P Q)

theorem mem (x : ℂ) : x ∈ P ↔ value C.poly x ∈ Q :=
  Set.ext_iff.mp C.punctures x

def f (x : Space P) : Space Q := of (value C.poly (coord x)) (fun h => coord_notMem x ((C.mem _).mpr h))

theorem onto : Surjective C.f := by
  intro x
  obtain ⟨u,hu⟩ := Belyi.onto C.pass.1 (coord x)
  have hn : u ∉ P := fun h => coord_notMem x (hu ▸ (C.mem u).mp h)
  exact ⟨of u hn,coord_injective hu⟩

theorem finite (x : Space Q) : (C.f ⁻¹' {x}).Finite := by
  apply ((finite_fiber C.pass.1 (coord x)).preimage coord_injective.injOn).subset
  intro u hu
  exact congrArg coord hu

def param : MvPolynomial (Fin 2) ℂ := aeval (MvPolynomial.X 1) (lifted C.poly)

theorem eval_param (z : Vec 2) : MvPolynomial.eval z C.param = value C.poly (z 1) := by
  change MvPolynomial.aeval z (aeval (MvPolynomial.X 1) (lifted C.poly)) = _
  rw [← aeval_algHom_apply,MvPolynomial.aeval_X]
  exact lifted_eval C.poly (z 1)

theorem parameter (x : Space P) : MvPolynomial.eval ((model P).chart 0 x) C.param = coord (C.f x) := by
  rw [C.eval_param]
  simp [f]

theorem regular : (model P).RegularInCharts (model Q) C.f := by
  intro x
  refine ⟨univ,0,0,![1,C.param],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨by simp,one_ne_zero,fun j => ?_⟩
  fin_cases j
  · simp
  · simpa using (C.parameter y).symm

theorem cover : IsCoveringMap C.regular.onPoints := by
  have he : (P : Set ℂ)ᶜ = value C.poly ⁻¹' (Q : Set ℂ)ᶜ := by rw [C.punctures,preimage_compl]
  let H := (classicalLine P).symm.trans (Homeomorph.setCongr he)
  exact (C.pass.covering.isCoveringMap_restrictPreimage.comp_homeomorph H).homeomorph_comp (classicalLine Q)

end PolynomialCover
end
end ZilberPink.Coordinates.AffineLine
