import ZilberPink.ArithmeticTowerPacket
import ZilberPink.GaloisPacketCurve

/-!
# One initial field suffices to descend every reduced marking on the curve
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

/-- Choose this initial field in the number-field packet theorem. No further
    extension of the marking field is needed to define the pointed cover. -/
theorem exists_packet_cover_field :
    ∃ B : IntermediateField ℚ Kbar, FiniteDimensional ℚ B ∧
      ∀ (E : IntermediateField ℚ Kbar), B ≤ E →
      ∀ (U T : Finset (M.Loops x)) (d : ℕ)
        (N : Markings (M.Loops x) (M.LoopCompletion x) U (Fin d) T (hG.galoisGroup hx))
        (p : E.fixingSubgroup →* N.kernel), N.α = hG.galoisAction hx →
        (∀ g, hG.inclusion hx (p g).val = g.val) →
      ∀ (v : N.State) (m : ℕ) (A : N.PacketField p v m),
        ∃ L : G.planeModel.Tower (M.point x), L.Realizes (N.finiteMatrices v m) ∧
          Model.Defined A.K L.u ∧ Model.Defined (M := Model.of L.A.joint) A.K L.u := by
  obtain ⟨B,hB,h⟩ := hG.exists_marked_field hx
  refine ⟨B,hB,fun E hE U T d N p ha hp v m A => ?_⟩
  exact hG.packet_kernel_cover hx N p ha hp A (h A.K (hE.trans A.base))

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
