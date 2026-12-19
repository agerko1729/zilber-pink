import ZilberPink.GateTransportWeight
import ZilberPink.GateTransportExistence
import ZilberPink.GateTangentRatio

/-!
# A sufficient comparison test without a discrepancy premise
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
variable {V : Variation M r} {hG hx} (A : hG.WordFrame hx V)
namespace WordFrame

def depth := (Trace.gram (A.N.ordinary A.state) A.N.w A.N.b).det.valuation

def count := A.U.card*A.D.s^2+A.D.s

/-- The fixed base and the word frame determine the permissible widths.
    No inequality about trace discrepancies is part of this definition. -/
def GoodWidth (θ : ℝ) : Prop := 0 < θ ∧ 2*(A.count : ℝ)*θ < 1

theorem exists_goodWidth : ∃ θ, A.GoodWidth θ := by
  refine ⟨1/(2*(A.count : ℝ)+1),by positivity,?_⟩
  rw [mul_one_div]
  exact (div_lt_one (by positivity)).mpr (lt_add_one _)

/-- This test applies even to the identity substitution. The classical
    metric is normalized in entropy units before taking the large-k limit. -/
def DigitTransport (θ : ℝ) (l : Ultrafilter ℝ) : Prop :=
  ∀ a ∈ tests A.N.u A.N.w, ∀ (g : ℝ → A.E.fixingSubgroup) (t : ℝ → ℕ),
    (∀ᶠ k in (l : Filter ℝ), width θ k ≤ t k ∧ t k ≤ width θ k + A.depth) →
    ∃ B : ∀ k, DigitMeasurement (Fin A.D.s) A.N.e (t k) (width θ k),
      Nonempty (Rectangle.Experiment l Real.log (width θ)
        (fun k => (B k).score (A.N.ordinary (A.p (g k) • A.state)) a))

theorem packets_small {θ : ℝ} (hθ : A.GoodWidth θ) (h ε : ℝ) (hh : 0 ≤ h) (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ t ≤ width θ k + A.depth, ∀ (K : A.N.PacketField A.p A.state (t+width θ k))
      (L : SubfieldQ) [FiniteDimensional ℚ L] (hL : K.K ≤ L) (g : GalQ),
      (1+h+Real.log k + (t+width θ k : ℕ))/(mass (packet hL g)*k) < ε :=
  A.N.uniform_mass A.p A.state hθ.1 (by simpa only [count,Fintype.card_coe,Fintype.card_fin] using hθ.2)
    hh hε A.depth

end WordFrame


end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
