import ZilberPink.AZFieldBound
import ZilberPink.AMExtension

/-!
# Finite component guarantee for the moving action

A bracket-preserving extension lands in the polynomial
closure of the geometric matrices on a finite-index
overgroup. It suffices that the geometric image contain
the integral moving loop matrices in the given field.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {D : V.MonodromySplit hs z} {K Γ : Type*} [Field K] [Group Γ]
    {N : Subgroup Γ} {σ : N →* Square K D.s} (A : D.AdjointExtension σ)

noncomputable def matrixAction : Γ →* Square K D.s :=
  Matrix.toLinAlgEquiv'.symm.toMonoidHom.comp A.action

theorem matrixAction_mulVec (g : Γ) (x : Fin D.s → K) :
    (A.matrixAction g).mulVec x = A.action g x := LinearMap.toMatrix'_mulVec _ _

theorem matrixAction_restricts (a : N) : A.matrixAction a = σ a := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [A.matrixAction_mulVec, A.restricts]
  rfl

theorem matrixAction_preserves (g : Γ) : D.E.PreservesBracket (A.matrixAction g) := by
  intro x y
  simp only [matrixAction_mulVec, A.bracket]

theorem continuous_matrixAction [TopologicalSpace Γ] [TopologicalSpace K]
    (hc : ∀ x, Continuous (fun g => A.action g x)) : Continuous A.matrixAction := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have he (g : Γ) : A.matrixAction g i j = A.action g (Pi.single j 1) i := by
    rw [← A.matrixAction_mulVec, Matrix.mulVec_single_one]
    rfl
  simp only [he]
  exact (continuous_apply i).comp (hc _)

noncomputable def geometricOvergroup : Subgroup Γ := closureSubgroup σ A.matrixAction

theorem le_geometricOvergroup : N ≤ A.geometricOvergroup :=
  le_closureSubgroup σ A.matrixAction A.matrixAction_restricts

theorem inClosure_of_mem_overgroup {g : Γ} (h : g ∈ A.geometricOvergroup) :
    InClosure K (range σ) (A.matrixAction g) := h.1

variable [CharZero K]

theorem finiteIndex_of_lie {I : Type*} {H : Set (Mat D.s)} (hH : RationalGroup H)
    (hl : lie D.E.bracketGroup ⊆ lie H) (R : I → Square ℤ D.s)
    (hR : ∀ T ∈ H, InClosure ℂ (range fun j => (R j).map (Int.castRingHom ℂ)) T)
    (hS : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ) :
    A.geometricOvergroup.FiniteIndex := by
  obtain ⟨k,hk⟩ := D.E.exists_coset_bound_field hH hl R hR hS
  apply finiteIndex_of_coset_bound _ k
  intro g
  let T := A.matrixAction
  obtain ⟨i,j,hij,hi,hj⟩ := hk (fun i => T (g i)) (fun i => T (g i)⁻¹)
    (fun i => A.matrixAction_preserves (g i)) (fun _ => by rw [← map_mul, inv_mul_cancel, map_one])
  refine ⟨i,j,hij,?_,?_⟩
  · rwa [map_mul]
  · rwa [mul_inv_rev, inv_inv, map_mul]

theorem finiteIndex_of_loop_subgroup {Δ : Subgroup (RationalChange D.s)}
    (hΔ : Δ.relIndex (D.moving.variation.monodromyGroup z) ≠ 0) (R : Δ → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ) :
    A.geometricOvergroup.FiniteIndex := by
  have he := lie_matrixClosure_subset (rational_matrixClosure Δ) hΔ (fun _ h => mem_matrixClosure Δ h.1)
  refine A.finiteIndex_of_lie (rational_matrixClosure Δ) (D.lie_bracketGroup_le.trans he) R ?_ hl
  intro T hT d v p hp
  refine MatrixWords.mem_affine_iff_inClosure.mp hT.2 d v p ?_
  rintro _ ⟨e,he,rfl⟩
  exact hp _ ⟨⟨e,he⟩, hR _⟩

variable (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)

include hR hl

theorem finiteIndex_geometricOvergroup : A.geometricOvergroup.FiniteIndex :=
  A.finiteIndex_of_loop_subgroup (by simp) R hR hl

theorem isOpen_geometricOvergroup [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hc : ∀ x, Continuous (fun g => A.action g x)) :
    IsOpen (A.geometricOvergroup : Set Γ) := by
  haveI := A.finiteIndex_geometricOvergroup R hR hl
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_closureSubgroup σ _ (A.continuous_matrixAction hc))

end ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension
