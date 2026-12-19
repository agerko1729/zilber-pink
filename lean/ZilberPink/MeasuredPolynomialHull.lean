import ZilberPink.MeasuredTensorSlots
import ZilberPink.Detector

/-!
# The hull in the basis dual to a polynomial lattice basis

The maximal minors of these columns are determinants
in the polynomial quotient. No estimate on the individual
coordinates in the lattice basis is required.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Module Set MvPolynomial
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ)
local notation "Idx" => Slot r d × Slot r d

variable {q : ℕ} (b : Basis (Fin q) ℂ (groupPolynomials G d))

def hullMatrix : Matrix Idx (Fin q) ℂ := fun i j => b.repr (slotOn G d i) j

theorem hullMatrix_integral (hb : Submodule.span ℤ (range b) = integralPolynomials G d) :
    FixedSpan.Integral (hullMatrix G d b) := by
  intro i j
  exact (mem_integralPolynomials_iff G d b hb _).mp (slotOn_integral G d i) j

theorem hullMatrix_independent : LinearIndependent ℂ (hullMatrix G d b).col := by
  apply span_flip_eq_top_iff_linearIndependent.mp
  change Submodule.span ℂ (range (b.equivFun.toLinearMap ∘ slotOn G d)) = ⊤
  rw [range_comp,← Submodule.map_span,span_slotOn,Submodule.map_top]
  exact b.equivFun.range

private def values (T : G) : Vec q := fun i => (b i).val T

private theorem span_values : Submodule.span ℂ (range (values G d b)) = ⊤ := by
  have hi : LinearIndependent ℂ (fun i => (b i).val) :=
    b.linearIndependent.map' (groupPolynomials G d).subtype (groupPolynomials G d).ker_subtype
  exact span_flip_eq_top_iff_linearIndependent.mpr hi

private theorem matrix_values (T : G) :
    (hullMatrix G d b).mulVecLin (values G d b T) = Stack.flatten (act d T.val) := by
  ext i
  let L := (LinearMap.proj T).comp (groupPolynomials G d).subtype
  have h := congrArg L (b.sum_repr (slotOn G d i))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  change (∑ j, b.repr (slotOn G d i) j * (b j).val T) = (slotOn G d i).val T
  exact h

theorem hullMatrix_span (X : Square r d) :
    Stack.flatten X ∈ Submodule.span ℂ (range (hullMatrix G d b).col) ↔ X ∈ hull d G := by
  let e := Stack.flatten (I := Slot r d)
  let f := values G d b
  let A := hullMatrix G d b
  have hf : Submodule.span ℂ (range f) = ⊤ := span_values G d b
  have he (T : G) : A.mulVecLin (f T) = e (act d T.val) := matrix_values G d b T
  have hi : A.mulVecLin '' range f = e.toLinearMap '' (act d '' G) := by
    ext y
    constructor
    · rintro ⟨_,⟨T,rfl⟩,rfl⟩
      exact ⟨_,⟨T.val,T.property,rfl⟩,(he T).symm⟩
    rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
    exact ⟨_,mem_range_self ⟨T,hT⟩,he ⟨T,hT⟩⟩
  have hz : Submodule.span ℂ (range A.col) = (hull d G).map e.toLinearMap := by
    rw [← Matrix.range_mulVecLin,← Submodule.map_top A.mulVecLin,← hf,Submodule.map_span,hi]
    exact (Submodule.map_span ..).symm
  rw [hz]
  exact ⟨fun ⟨Y,hY,h⟩ => e.injective h ▸ hY,fun h => ⟨X,h,rfl⟩⟩

theorem hullMatrix_minor (s : Fin q → Idx) :
    Plucker.minors (hullMatrix G d b) s = b.det (slotOn G d ∘ s) := by
  rw [Plucker.minors,b.det_apply,← Matrix.det_transpose]
  rfl

end
end ZilberPink.Coordinates.Jets
