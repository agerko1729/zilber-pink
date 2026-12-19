import ZilberPink.ACCRowDefs
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Scalar extension of the equation space

The comparison hypothesis identifies the dyadic
equation space on the given matrix image with the
scalar extension of the rational equation space of
the complex group, in the chosen degree.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open Coordinates
local notation "K" => ℚ_[2]

private theorem reflect_span {n : ℕ} (S : Submodule ℚ (Fin n → ℚ)) (v : Fin n → ℚ) :
    (algebraMap ℚ K ∘ v) ∈ Submodule.span K ((fun x => algebraMap ℚ K ∘ x) '' (S : Set _)) ↔ v ∈ S := by
  refine ⟨fun hv => ?_,fun h => Submodule.subset_span ⟨v,h,rfl⟩⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S v).mp
  intro f hf
  obtain ⟨w,rfl⟩ := (dotProductEquiv ℚ (Fin n)).surjective f
  let L := dotProductBilin K K (algebraMap ℚ K ∘ w)
  have he : Submodule.span K ((fun x => algebraMap ℚ K ∘ x) '' (S : Set _)) ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    have hz : dotProduct w x = 0 := (Submodule.mem_dualAnnihilator _).mp hf x hx
    change dotProduct (algebraMap ℚ K ∘ w) (algebraMap ℚ K ∘ x) = 0
    rw [← RingHom.map_dotProduct,hz,map_zero]
  have hh : dotProduct (algebraMap ℚ K ∘ w) (algebraMap ℚ K ∘ v) = 0 := he hv
  rw [← RingHom.map_dotProduct] at hh
  exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).mp hh

def rationalKernel (G : Set (Mat r)) (d : ℕ) : Submodule ℚ (Fin (Poly.width r d) → ℚ) where
  carrier := {v | ∀ T ∈ G, dotProduct (evaluation d T) (algebraMap ℚ ℂ ∘ v) = 0}
  zero_mem' := by simp [dotProduct]
  add_mem' hv hw T hT := by
    simpa only [dotProduct,Function.comp_apply,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib,add_zero]
      using congrArg₂ (· + ·) (hv T hT) (hw T hT)
  smul_mem' c v hv T hT := by
    simpa only [dotProduct,Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm _ (algebraMap ℚ ℂ c),
      ← Finset.mul_sum,mul_zero] using congrArg (algebraMap ℚ ℂ c * ·) (hv T hT)

def FieldEquationsAgree (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ) (G : Set (Mat r)) : Prop :=
  ∀ v : Fin (Poly.width r d) → K, (∀ g, Poly.applyAt ((τ g).map (algebraMap R K)) (Poly.decode K r d v) = 0) ↔
    v ∈ Submodule.span K ((fun x => algebraMap ℚ K ∘ x) '' (rationalKernel G d : Set _))

theorem FieldEquationsAgree.integral {τ : Γ →* Matrix (Fin r) (Fin r) R} {G : Set (Mat r)}
    (h : FieldEquationsAgree τ d G) : EquationsAgree τ d G := by
  intro p
  obtain ⟨v,rfl⟩ := (Poly.decode ℤ r d).surjective p
  let w : Fin (Poly.width r d) → ℚ := fun j => v j
  have hw : (algebraMap ℚ K ∘ w) = Int.castRingHom K ∘ v := funext fun j => map_intCast _ (v j)
  have he := (h (algebraMap ℚ K ∘ w)).trans (reflect_span (rationalKernel G d) w)
  rw [hw] at he
  have hk (g : Γ) :
      Poly.applyAt ((τ g).map (algebraMap R K)) (Poly.decode K r d (Int.castRingHom K ∘ v)) =
        algebraMap R K (eval₂ (Int.castRingHom R) (coordinates (τ g)) (Poly.decode ℤ r d v).val) := by
    change eval (coordinates _) (Poly.decode K r d (Int.castRingHom K ∘ v)).val = _
    rw [← Poly.map_decode,eval_map,eval₂_comp_left,
      show (algebraMap R K).comp (Int.castRingHom R) = Int.castRingHom K from Subsingleton.elim _ _]
    rfl
  change _ ↔ ∀ T ∈ G, dotProduct (evaluation d T) (algebraMap ℚ ℂ ∘ w) = 0 at he
  rw [show algebraMap ℚ ℂ ∘ w = (fun i => (v i:ℂ)) from funext fun i => map_intCast _ (v i)] at he
  simpa only [hk,map_eq_zero_iff _ (IsFractionRing.injective R K),evaluation_integral] using he

end MatrixRows

end
end ZilberPink.DyadicOrbit
