import ZilberPink.StrataTubeAdjoin

/-!
# Transcendence parameters for finite coefficient fields and their transport
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

theorem exists_basis_tuple (P : Finset ℂ) :
    ∃ (k : ℕ) (a : Vec k), AlgebraicIndependent ℚ a ∧ range a ⊆ P ∧ (P : Set ℂ) ⊆ generated a := by
  let M := AlgebraicIndependent.matroid ℚ ℂ
  obtain ⟨I,hI⟩ := M.exists_isBasis (P : Set ℂ) (by simp [M])
  letI := (P.finite_toSet.subset hI.subset).fintype
  let e := (Fintype.equivFin I).symm
  let a := (Subtype.val : I → ℂ) ∘ e
  have ha : AlgebraicIndependent ℚ (Subtype.val : I → ℂ) := hI.indep
  have he : range a = I := by ext x;exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property,fun h => ⟨e.symm ⟨x,h⟩,by simp [a]⟩⟩
  exact ⟨_,a,ha.comp _ e.injective,he.symm ▸ hI.subset,by rw [generated,he];exact hI.subset_closure⟩

theorem act_mem_generated (σ : ArithmeticAut) (a : Vec k) {t : ℂ} (h : t ∈ generated a) :
    σ t ∈ generated (σ ∘ a) := by
  let s := (σ.restrictScalars ℚ).toAlgHom
  let F := tupleField a
  let K := tupleField (σ ∘ a)
  have he : F.map s = K := by
    unfold F K tupleField
    rw [IntermediateField.adjoin_map,Set.range_comp]
    rfl
  let b : F →+* K := {
    toFun := fun x => ⟨σ x.val,by rw [← he]; exact ⟨_,x.property,rfl⟩⟩
    map_one' := Subtype.ext (map_one σ)
    map_mul' := fun _ _ => Subtype.ext (map_mul σ _ _)
    map_zero' := Subtype.ext (map_zero σ)
    map_add' := fun _ _ => Subtype.ext (map_add σ _ _) }
  have hh := IsIntegral.map_of_comp_eq b σ.toRingHom (RingHom.ext fun _ => rfl)
    ((mem_generated_field a t).mp h).isIntegral
  exact (mem_generated_field _ _).mpr hh.isAlgebraic

theorem independent_specializes {a : Vec k} (h : AlgebraicIndependent ℚ a) (b : Vec k) :
    Specialization.Specializes a b := by
  intro p hp
  have he := algebraicIndependent_iff_injective_aeval.mp h.algebraicClosure
  have hz : p = 0 := he (hp.trans (map_zero (MvPolynomial.aeval a)).symm)
  rw [hz]
  exact MvPolynomial.eval₂_zero ..


end TubeModel
end
end ZilberPink.Coordinates
