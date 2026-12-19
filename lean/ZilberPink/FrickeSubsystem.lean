import ZilberPink.ArithmeticCurveAdjoint
import ZilberPink.MovingTraceOrbit

/-!
# Passing a finite arithmetic trace orbit to an integral subsystem
-/

namespace ZilberPink.Coordinates.Variation

open Set Function Trace ZilberPink.Arithmetic
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {E : IntegralEmbedding r s}

namespace Subsystem

variable (D : V.Subsystem E) (x : X)

theorem intertwine_integerPi (g : M.Loops x) :
    E.entry * D.variation.integerPiMatrices x g = V.integerPiMatrices x g * E.entry := by
  apply Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul,integerPiMatrices_cast,integerPiMatrices_cast]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact D.intertwine_transport γ

theorem intertwine_dyadicPi (g : M.LoopCompletion x) :
    E.entry.map (Int.castRingHom ℚ_[2]) * D.variation.dyadicPi x g =
      V.dyadicPi x g * E.entry.map (Int.castRingHom ℚ_[2]) := by
  let A := E.entry.map (Int.castRingHom ℚ_[2])
  have h₁ : Continuous (fun g => A * D.variation.dyadicPi x g) :=
    continuous_const.matrix_mul (dyadic_continuous _)
  have h₂ : Continuous (fun g => V.dyadicPi x g * A) :=
    (dyadic_continuous _).matrix_mul continuous_const
  refine completed_ext h₁ h₂ ?_ g
  intro u
  simp only [dyadicPi,dyadic_eta,A,← Matrix.map_mul,D.intertwine_integerPi]

variable [IrreducibleSpace X] {B : Type} {α : B → MulAut (M.LoopCompletion x)}

theorem finite_dyadic_orbit (hs : M.Smooth)
    (h : (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite) :
    (traceOrbit α (matrixTrace (D.variation.dyadicPi x))).Finite := by
  let A := E.entry.map (Int.castRingHom ℚ_[2])
  have hin : LeftInverse (E.retract.map (Int.castRingHom ℚ_[2])).mulVec A.mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec,show A = E.entry.map _ from rfl,← Matrix.map_mul,E.left_inv]
    simp
  refine finite_traceOrbit_submatrix α _ _ (V.dyadicPi_separates x hs)
    (Matrix.toLin' A) hin.injective ?_ h
  intro g v
  change A.mulVec ((D.variation.dyadicPi x g).mulVec v) = (V.dyadicPi x g).mulVec (A.mulVec v)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,D.intertwine_dyadicPi]

end Subsystem
end
end ZilberPink.Coordinates.Variation
