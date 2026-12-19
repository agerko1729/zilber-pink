import ZilberPink.AdjointTraceShort
import ZilberPink.AdjointTraceSubstitution
import ZilberPink.PowerTraceAdjoint
import ZilberPink.WeilPacketArithmetic
import ZilberPink.WeilReturnArithmetic

/-!
# The original trace has finite orbit exactly when the moving adjoint does
-/

namespace ZilberPink.Coordinates

open Arithmetic Tannakian
noncomputable section

variable {X B : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {x : X}

namespace Variation.MonodromySplit

theorem finite_dyadic_moving_iff (D : V.MonodromySplit hs x)
    {α : B → MulAut (M.LoopCompletion x)} (ha : ∀ b, Continuous (α b)) :
    (traceOrbit α (matrixTrace (D.moving.variation.dyadicPi x))).Finite ↔
      (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite :=
  ⟨fun h => V.finite_dyadic_of_values ha hs fun _ => D.finite_original_values h _,D.finite_dyadic_moving⟩

end Variation.MonodromySplit

namespace AffineLine

variable {P : Finset ℂ} {x : Space P} (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) {V : Variation (model P) r} (D : V.MonodromySplit (smooth P) x)

theorem hasAdjoint_iff_finiteTrace : HasAdjoint hP hx D ↔
    (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite :=
  (hasAdjoint_iff hP hx D).trans (D.finite_dyadic_moving_iff (galoisAction_apply_continuous hP hx))

theorem hasAdjoint_iff_original_returns : HasAdjoint hP hx D ↔ HodgeReturns hP hx V :=
  (hasAdjoint_iff_finiteTrace hP hx D).trans (finite_traceOrbit_iff_hodgeReturns hP hx V)

theorem hasAdjoint_of_virtual_tensor {W : Variation (model P) s} (E : W.MonodromySplit (smooth P) x)
    (hd : HasAdjoint hP hx D)
    (ht : VirtuallyTensorSubquotient (V.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    HasAdjoint hP hx E :=
  hasAdjoint_of_finiteTrace hP hx E (V.finite_dyadic_of_virtual_tensor W (smooth P)
    (galoisAction_apply_continuous hP hx) ((hasAdjoint_iff_finiteTrace hP hx D).mp hd) ht)

end AffineLine

namespace ProjectiveModel.CurveProjection.Arithmetic

variable {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) (hx : M.AlgebraicPoint x)
    (D : V.MonodromySplit hs x)

theorem hasAdjoint_iff_finiteTrace : hG.HasAdjoint hx D ↔ hG.FiniteTrace hx V :=
  (hG.hasAdjoint_iff hx D).trans (D.finite_dyadic_moving_iff (hG.continuous_galoisAction_apply hx))

theorem hasAdjoint_iff_original_smallTraceReturns : hG.HasAdjoint hx D ↔ hG.SmallTraceReturns hx V :=
  (hG.hasAdjoint_iff_finiteTrace hx D).trans (hG.finiteTrace_iff_smallTraceReturns hx hs V)

open Filter in
theorem hasAdjoint_iff_original_packets {S : Set (M.Loops x)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    hG.HasAdjoint hx D ↔ ∃ᶠ n in atTop, hG.PacketPasses hx hs V S n :=
  (hG.hasAdjoint_iff_finiteTrace hx D).trans (hG.finiteTrace_iff_packetPasses hx hs V hS hg)

open Filter in
theorem eventually_uniform_adjoint_packets (hs : M.Smooth) {S : Set (M.Loops x)}
    (hS : S.Finite) (hg : Submonoid.closure S = ⊤) (R : ℕ) :
    ∀ᶠ n in atTop, ∀ r ≤ R, ∀ V : Variation M r, ∀ D : V.MonodromySplit hs x,
      hG.HasAdjoint hx D ↔ hG.PacketPasses hx hs V S n := by
  filter_upwards [hG.eventually_uniform_packet_test hx hs hS hg R] with n h r hr V D
  exact (hG.hasAdjoint_iff_finiteTrace hx D).trans (h r hr V)

theorem hasAdjoint_of_virtual_tensor {W : Variation M s} (E : W.MonodromySplit hs x)
    (hd : hG.HasAdjoint hx D)
    (ht : VirtuallyTensorSubquotient (V.piMatrices (M.point x)) (W.piMatrices (M.point x))) :
    hG.HasAdjoint hx E :=
  hG.hasAdjoint_of_finiteTrace hx E (V.finite_dyadic_of_virtual_tensor W hs (hG.continuous_galoisAction_apply hx)
    ((hG.hasAdjoint_iff_finiteTrace hx D).mp hd) ht)

end ProjectiveModel.CurveProjection.Arithmetic
end
end ZilberPink.Coordinates
