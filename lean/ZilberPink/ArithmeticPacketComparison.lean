import ZilberPink.ArithmeticPacketExistence
import ZilberPink.ArithmeticCurveAdjoint

/-!
# An exact comparison criterion on a fixed arithmetic curve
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

omit [IrreducibleSpace X] in
theorem Discrepancy.infinite_orbit {V : Variation M r} {l : Ultrafilter ℝ}
    (A : hG.Discrepancy hx V l) : ¬ hG.FiniteTrace hx V := by
  intro h
  have he := (A.N.matrixOrbit_finite_iff_fixed (V.integerPiMatrices x) A.state A.dense A.gram
    (A.integral hG hx)).mp (by rw [A.action];exact h)
  obtain ⟨k,hk⟩ := A.pair.candidate.exists
  have hd := hk.2.2.2.1
  exact hd (congrArg (fun t => coefficient (A.N.ordinary t) A.N.e A.pair.a) (he _))

/-- A sufficient comparison hypothesis for the two chosen embedding packets.
    The points and laws in this assertion are not constructed by the reduction. -/
def PacketComparison : Prop := ∀ A : hG.Discrepancy hx V l,
  Nonempty (Rectangle.Experiment l Real.log (width A.θ) A.pair.entropy)

/-- The implication from finite orbit is vacuous. The reverse implication
    uses existence of actual packets for a putative infinite orbit. -/
theorem packetComparison_iff (hl : (l : Filter ℝ) ≤ atTop) :
    hG.PacketComparison hx V l ↔ hG.FiniteTrace hx V := by
  constructor
  · intro h
    by_contra! hi
    have hr : 0 < r := by
      by_contra! h₀
      have h' : r = 0 := Nat.eq_zero_of_le_zero h₀
      subst r
      apply hi
      refine (finite_singleton (fun _ => (0:ℚ_[2]))).subset ?_
      rintro _ ⟨g,rfl⟩
      exact funext fun _ => by simp [matrixTrace,Matrix.trace]
    obtain ⟨A⟩ := hG.exists_discrepancy hx V l hl hr hi
    exact A.pair.no_experiment hl A.positive ⟨_,A.integral hG hx _⟩ (h A)
  exact fun h A => (A.infinite_orbit hG hx h).elim

theorem hasAdjoint_iff_comparison {hs : M.Smooth} (D : V.MonodromySplit hs x) (hl : (l : Filter ℝ) ≤ atTop) :
    hG.HasAdjoint hx D ↔ hG.PacketComparison hx D.moving.variation l :=
  (hG.hasAdjoint_iff hx D).trans (hG.packetComparison_iff hx _ l hl).symm

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
