import ZilberPink.PowerTraceRestriction
import ZilberPink.TannakianAdjoint

/-!
# Arithmetic realization from ordinary loop identities after a finite cover
-/

namespace ZilberPink.Coordinates

open Arithmetic Tannakian
noncomputable section

namespace AffineLine

variable {P : Finset ℂ} {x : Space P} {r s : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model P) r) (W : Variation (model P) s)

theorem exists_arithmeticAdjoint_of_virtual_tensor
    (ho : (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite)
    (hf : VirtuallyTensorSubquotient (V.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    ∃ D : W.MonodromySplit (smooth P) x, HasAdjoint hP hx D :=
  exists_arithmeticAdjoint_of_finiteTrace hP hx
    (V.finite_dyadic_of_virtual_tensor W (smooth P) (galoisAction_apply_continuous hP hx) ho hf)

theorem exists_arithmeticAdjoint_of_virtual_rigid_tensor
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x)
    (ht : VirtuallyTensorSubquotient (V.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    ∃ D : W.MonodromySplit (smooth P) x, HasAdjoint hP hx D :=
  exists_arithmeticAdjoint_of_virtual_tensor hP hx V W (finite_traceOrbit_of_index hP hx V hi hr) ht

theorem exists_arithmeticAdjoint_of_virtual_reflection_tensor {x : Space Fricke.points}
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model Fricke.points) r)
    (W : Variation (model Fricke.points) s) (hr : HasReflection V x)
    (ht : VirtuallyTensorSubquotient (V.piMatrices ((model Fricke.points).point x))
      (W.piMatrices ((model Fricke.points).point x))) :
    ∃ D : W.MonodromySplit (smooth Fricke.points) x, HasAdjoint algebraic_zero_one hx D :=
  exists_arithmeticAdjoint_of_virtual_tensor _ hx V W (finite_traceOrbit_of_reflection hx V hr) ht

theorem exists_arithmeticAdjoint_of_virtual_rank_two_tensor {x : Space Fricke.points}
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model Fricke.points) 2)
    (W : Variation (model Fricke.points) s)
    (ht : VirtuallyTensorSubquotient (V.piMatrices ((model Fricke.points).point x))
      (W.piMatrices ((model Fricke.points).point x))) :
    ∃ D : W.MonodromySplit (smooth Fricke.points) x, HasAdjoint algebraic_zero_one hx D :=
  exists_arithmeticAdjoint_of_virtual_tensor _ hx V W (finite_traceOrbit_rank_two hx V) ht

end AffineLine

namespace ProjectiveModel.CurveProjection.Arithmetic

variable {X I : Type} [TopologicalSpace X] [IrreducibleSpace X] {n s : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    (hs : M.Smooth) {r : I → ℕ} (V : ∀ i, Variation M (r i)) (W : Variation M s)

theorem exists_arithmeticAdjoint_of_joint_restriction (hv : ∀ i, hG.FiniteTrace hx (V i))
    (H : Subgroup (M.Loops x)) (hi : H.FiniteIndex)
    (hf : matrixTrace ((W.piMatrices (M.point x)).comp H.subtype) ∈
      joint (fun i => ((V i).piMatrices (M.point x)).comp H.subtype)) :
    ∃ D : W.MonodromySplit hs x, hG.HasAdjoint hx D := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth hs x
  exact ⟨D,hG.hasAdjoint_of_finiteTrace hx D
    (W.finite_dyadic_of_joint_restriction hs (hG.continuous_galoisAction_apply hx) V hv H hi hf)⟩

end ProjectiveModel.CurveProjection.Arithmetic
end
end ZilberPink.Coordinates
