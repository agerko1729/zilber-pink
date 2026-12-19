import ZilberPink.TannakianRegular
import ZilberPink.TSTensor
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Complex subquotients of finite sums and tensor products of a representation and its dual
-/

namespace ZilberPink.Tannakian

open Coordinates Arithmetic Function
open scoped ComplexOrder
noncomputable section

variable {G : Type} [Group G] {r s t : ℕ}

/-- The two maps are over the complex numbers. The intermediate matrix describes
the operator induced on the invariant subspace in a choice of basis. -/
def Subquotient (A : G → Mat t) (τ : G →* Mat s) : Prop :=
  ∃ (u : ℕ) (i : Matrix (Fin t) (Fin u) ℂ) (p : Matrix (Fin s) (Fin u) ℂ),
    Injective i.mulVec ∧ Surjective p.mulVec ∧
    ∀ g, ∃ B : Mat u, A g * i = i * B ∧ p * B = τ g * p

def TensorSubquotient (ρ : G →* Mat r) (τ : G →* Mat s) : Prop :=
  ∃ (t : ℕ) (E : TensorExpr r t), Subquotient (E.action ∘ ρ) τ

theorem Subquotient.factor {A : G → Mat t} {τ : G →* Mat s} (h : Subquotient A τ) :
    ∃ (P : Matrix (Fin s) (Fin t) ℂ) (Q : Matrix (Fin t) (Fin s) ℂ),
      ∀ g, τ g = P * A g * Q := by
  obtain ⟨u,i,p,hi,hp,he⟩ := h
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hp
  let K := i.conjTranspose * i
  have hK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self i hi).isUnit
  let L := K⁻¹ * i.conjTranspose
  have hL : L * i = 1 := by rw [show L = _ from rfl,Matrix.mul_assoc]; exact K.nonsing_inv_mul hK
  refine ⟨p*L,i*R,fun g => ?_⟩
  obtain ⟨B,hB,hB'⟩ := he g
  symm
  rw [← Matrix.mul_assoc _ i R, Matrix.mul_assoc _ (A g), hB, ← Matrix.mul_assoc _ i B,
    Matrix.mul_assoc p, hL, Matrix.mul_one, hB', Matrix.mul_assoc, hR, Matrix.mul_one]

theorem Subquotient.entries_mem {A : G → Mat t} {τ : G →* Mat s} (h : Subquotient A τ)
    (V : Submodule ℂ (G → ℂ)) (ha : ∀ i j, (fun g => A g i j) ∈ V) :
    ∀ i j, (fun g => τ g i j) ∈ V := by
  obtain ⟨P,Q,he⟩ := h.factor
  intro i j
  simp only [he]
  exact sandwich_mem V A ha P Q _ _

theorem TensorSubquotient.character_mem {ρ : G →* Mat r} {τ : G →* Mat s}
    (h : TensorSubquotient ρ τ) : matrixTrace τ ∈ coefficients ρ := by
  obtain ⟨t,E,h⟩ := h
  apply trace_mem (coefficients ρ).toSubmodule τ
  refine h.entries_mem _ fun i j => ?_
  have hi (g : G) : (ρ g).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map ρ)).ne_zero
  exact regular_mem ρ (fun _ => rational_GL.mem_of_affine) hi
    (((E.regularHom rational_GL).groupRegularHom rational_GL).regular i j)

end
end ZilberPink.Tannakian
