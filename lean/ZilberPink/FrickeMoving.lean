import ZilberPink.FrickeSubsystem

/-!
# The original arithmetic trace controls the moving adjoint
-/

namespace ZilberPink.Coordinates

open Set Function Trace ZilberPink.Arithmetic
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth} {x : X}

namespace Variation

variable (V : Variation M r)

private theorem integer_end_trace (hs : M.Smooth) (a : M.Loops x) :
    ((V.based hs x).endomorphisms.integerPiMatrices x a).trace =
      (V.integerPiMatrices x a).trace * (V.integerPiMatrices x a⁻¹).trace := by
  apply (Int.cast_injective (α := ℂ))
  change (Int.castRingHom ℂ) _ = (Int.castRingHom ℂ) _
  rw [map_mul,AddMonoidHom.map_trace,AddMonoidHom.map_trace,AddMonoidHom.map_trace,
    integerPiMatrices_cast,integerPiMatrices_cast,integerPiMatrices_cast]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (.mk γ) = a at hγ
  subst a
  change ((V.based hs x).endomorphisms.transportChange γ).l.trace =
    (V.transportChange γ).l.trace * (V.transportChange γ.symm).l.trace
  rw [trace_end_transport,based_loop,based_loop]

theorem dyadic_end_trace (hs : M.Smooth) (a : M.LoopCompletion x) :
    matrixTrace ((V.based hs x).endomorphisms.dyadicPi x) a =
      matrixTrace (V.dyadicPi x) a * matrixTrace (V.dyadicPi x) a⁻¹ := by
  let U := (V.based hs x).endomorphisms
  have hc {s : ℕ} (W : Variation M s) : Continuous (matrixTrace (W.dyadicPi x)) :=
    continuous_finsetSum Finset.univ fun i _ => (dyadic_continuous (W.integerPiMatrices x)).matrix_elem i i
  refine completed_ext (hc U) ((hc V).mul ((hc V).comp continuous_inv)) ?_ a
  intro u
  change (U.dyadicPi x (eta _ u)).trace =
    (V.dyadicPi x (eta _ u)).trace * (V.dyadicPi x (eta _ u)⁻¹).trace
  rw [← map_inv]
  simp only [dyadicPi,dyadic_eta,← AddMonoidHom.map_trace,← map_mul]
  exact congrArg (Int.castRingHom ℚ_[2]) (integer_end_trace V hs u)

variable {V} {B : Type} {α : B → MulAut (M.LoopCompletion x)}

theorem MonodromySplit.finite_dyadic_moving (D : V.MonodromySplit hs x)
    (h : (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite) :
    (traceOrbit α (matrixTrace (D.moving.variation.dyadicPi x))).Finite := by
  apply D.moving.finite_dyadic_orbit x hs
  let F := fun (χ : M.LoopCompletion x → ℚ_[2]) (a : M.LoopCompletion x) => χ a * χ a⁻¹
  refine (h.image F).subset ?_
  rintro _ ⟨g,rfl⟩
  refine ⟨_,mem_range_self g,funext fun a => ?_⟩
  change matrixTrace (V.dyadicPi x) (α g a) * matrixTrace (V.dyadicPi x) (α g a⁻¹) = _
  rw [map_inv]
  exact (V.dyadic_end_trace hs _).symm

end Variation

namespace ProjectiveModel.CurveProjection.Arithmetic

theorem hasAdjoint_of_finiteTrace {P : Finset ℂ} {G : M.CurveProjection P}
    (hG : G.Arithmetic) (hx : M.AlgebraicPoint x) {V : Variation M r} (D : V.MonodromySplit hs x)
    (h : hG.FiniteTrace hx V) : hG.HasAdjoint hx D :=
  (hG.hasAdjoint_iff hx D).mpr (D.finite_dyadic_moving h)

end ProjectiveModel.CurveProjection.Arithmetic
end
end ZilberPink.Coordinates
