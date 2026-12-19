import ZilberPink.ArithmeticPacketComparison
import ZilberPink.AAHIntegral

/-!
# Integral Hodge data to be used at every level of an arithmetic curve
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)


open GaloisPacket Module
variable (V : Variation M r)

/-- The initial tuple is required to come from the actual integral
    order system of the variation, with its cyclic vector and Hodge row. -/
structure WordFrame where
  D : V.SquareSpan x G.smooth.smooth
  B : Basis (Fin D.s) ℤ (V.loopOrder x)
  U : Finset (M.Loops x)
  T : Finset (M.Loops x)
  N : Markings (M.Loops x) (M.LoopCompletion x) U (Fin D.s) T (hG.galoisGroup hx)
  first : N.e.val = 0
  basis : B N.e = 1
  dense : N.ι = eta _
  words : N.u = Subtype.val
  action : N.α = hG.galoisAction hx
  state : N.State
  actual : N.ordinary state = reduce (Int.castRingHom ℤ_[2]) (D.orderPointed B)
  character : coefficient state.full N.e = dyadicCharacter (V.integerPiMatrices x)
  gram : (Trace.gram (N.ordinary state) N.w N.b).det ≠ 0
  E : SubfieldQ
  [finite : FiniteDimensional ℚ E]
  p : E.fixingSubgroup →* N.kernel
  lifts : ∀ g, hG.inclusion hx (p g).val = g.val
  index : (N.kernel.subtype.comp p).range.FiniteIndex
  continuous : ∀ a, Continuous (fun g => N.α (p g).val (N.ι a))
  curve : ∀ K : SubfieldQ, E ≤ K → K.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) → Model.Defined K (G.planeMark x)

attribute [instance] WordFrame.finite

variable {V} (A : hG.WordFrame hx V)

theorem WordFrame.integral (a : M.Loops x) :
    coefficient (A.N.ordinary A.state) A.N.e a = ((V.integerPiMatrices x a).trace : ℤ_[2]) := by
  change coefficient A.state.full A.N.e (A.N.ι a) = _
  rw [A.dense,A.character,dyadicCharacter_eta]

theorem WordFrame.cover (m : ℕ) (K : A.N.PacketField A.p A.state m) :
    ∃ L : G.planeModel.Tower (M.point x), L.Realizes (A.N.finiteMatrices A.state m) ∧
      Model.Defined K.K L.u ∧ Model.Defined (M := Model.of L.A.joint) K.K L.u :=
  hG.packet_kernel_cover hx A.N A.p A.action A.lifts K (A.curve K.K K.base)


end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
