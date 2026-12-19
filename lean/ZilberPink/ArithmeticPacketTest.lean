import ZilberPink.ArithmeticTowerEmbeddings
import ZilberPink.RectangleObstruction

/-!
# Discrepancies with actual embedding packets and kernel covers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

open GaloisPacket
variable (V : Variation M r) (l : Ultrafilter ℝ)

/-- A sequence of possible discrepancies for one fixed variation and one fixed word. -/
structure Discrepancy where
  U : Finset (M.Loops x)
  T : Finset (M.Loops x)
  d : ℕ
  bound : d ≤ r*r
  N : Markings (M.Loops x) (M.LoopCompletion x) U (Fin d) T (hG.galoisGroup hx)
  dense : N.ι = eta _
  words : N.u = Subtype.val
  action : N.α = hG.galoisAction hx
  state : N.State
  character : coefficient state.full N.e = dyadicCharacter (V.integerPiMatrices x)
  gram : (Trace.gram (N.ordinary state) N.w N.b).det ≠ 0
  E : SubfieldQ
  [finite : FiniteDimensional ℚ E]
  p : E.fixingSubgroup →* N.kernel
  lifts : ∀ g, hG.inclusion hx (p g).val = g.val
  θ : ℝ
  positive : 0 < θ
  short : 2*((U.card*d^2 + d : ℕ):ℝ)*θ < 1
  pair : N.PairSequence p state θ l
  curve : Model.Defined E (G.planeMark x)
  cover : ℝ → G.planeModel.Tower (M.point x)
  realizes : ∀ k, (cover k).Realizes (N.finiteMatrices state (pair.t k + width θ k))
  equations : ∀ k, Model.Defined (pair.K k).K (cover k).u
  graph : ∀ k, Model.Defined (M := Model.of (cover k).A.joint) (pair.K k).K (cover k).u

attribute [instance] Discrepancy.finite

omit [IrreducibleSpace X] in
theorem Discrepancy.integral {V : Variation M r} {l : Ultrafilter ℝ} (A : hG.Discrepancy hx V l) (w : M.Loops x) :
    coefficient (A.N.ordinary A.state) A.N.e w = ((V.integerPiMatrices x w).trace : ℤ_[2]) := by
  change coefficient A.state.full A.N.e (A.N.ι w) = _
  rw [A.dense,A.character,dyadicCharacter_eta]

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
