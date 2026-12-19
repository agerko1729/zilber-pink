import ZilberPink.TannakianVariation
import ZilberPink.ScottRealization
import ZilberPink.ReflectionAdjoint

/-!
# Realizing moving adjoints of systems obtained from arithmetic monodromy coefficients
-/

namespace ZilberPink.Coordinates

open Tannakian Arithmetic
noncomputable section

namespace AffineLine

variable {P : Finset ℂ} {x : Space P} {r s : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model P) r) (W : Variation (model P) s)

theorem exists_arithmeticAdjoint_of_character
    (ho : (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite)
    (hf : matrixTrace (W.piMatrices ((model P).point x)) ∈ coefficients (V.piMatrices ((model P).point x))) :
    ∃ D : W.MonodromySplit (smooth P) x, HasAdjoint hP hx D :=
  exists_arithmeticAdjoint_of_finiteTrace hP hx (V.finite_dyadic_of_character W (smooth P) ho hf)

theorem exists_arithmeticAdjoint_of_rigid_tensor
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x)
    (ht : TensorSubquotient (V.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    ∃ D : W.MonodromySplit (smooth P) x, HasAdjoint hP hx D :=
  exists_arithmeticAdjoint_of_character hP hx V W (finite_traceOrbit_of_index hP hx V hi hr) ht.character_mem

theorem exists_arithmeticAdjoint_of_reflection_tensor {x : Space Fricke.points}
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model Fricke.points) r)
    (W : Variation (model Fricke.points) s) (hr : HasReflection V x)
    (ht : TensorSubquotient (V.piMatrices ((model Fricke.points).point x))
      (W.piMatrices ((model Fricke.points).point x))) :
    ∃ D : W.MonodromySplit (smooth Fricke.points) x, HasAdjoint algebraic_zero_one hx D :=
  exists_arithmeticAdjoint_of_character _ hx V W (finite_traceOrbit_of_reflection hx V hr) ht.character_mem

theorem exists_arithmeticAdjoint_of_rank_two_tensor {x : Space Fricke.points}
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model Fricke.points) 2)
    (W : Variation (model Fricke.points) s)
    (ht : TensorSubquotient (V.piMatrices ((model Fricke.points).point x))
      (W.piMatrices ((model Fricke.points).point x))) :
    ∃ D : W.MonodromySplit (smooth Fricke.points) x, HasAdjoint algebraic_zero_one hx D :=
  exists_arithmeticAdjoint_of_character _ hx V W (finite_traceOrbit_rank_two hx V) ht.character_mem

end AffineLine

namespace ProjectiveModel.CurveProjection.Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
    (hs : M.Smooth) {V : Variation M r} {W : Variation M s}

theorem exists_arithmeticAdjoint_of_character (hv : hG.FiniteTrace hx V)
    (hf : matrixTrace (W.piMatrices (M.point x)) ∈ coefficients (V.piMatrices (M.point x))) :
    ∃ D : W.MonodromySplit hs x, hG.HasAdjoint hx D := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth hs x
  exact ⟨D,hG.hasAdjoint_of_finiteTrace hx D (V.finite_dyadic_of_character W hs hv hf)⟩

end ProjectiveModel.CurveProjection.Arithmetic
end
end ZilberPink.Coordinates
