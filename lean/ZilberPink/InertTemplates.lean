import ZilberPink.InertOrbit
import ZilberPink.LocalPacketTuple

/-!
# Normalizing by the relative degree

The polynomial degree is over the independent
coordinate. An upper bound on its ratio to the
degree over the sheet can be absorbed in the
saving exponent.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation Coordinates

def Datum.Admissible (T : Datum) (z : ℂ) (p : Polynomial ℂ) : Prop :=
  (∃ (F : Polynomial (Polynomial (𝓞 T.E))) (d : ℕ),
    (Ramification T.P F d ∨ Inert T.P F d ∨ PrimeFiber T.P F d) ∧ p = fiber (base T.E) F z) ∨
    ∃ f, Ramified T.P f ∧ p = view (embed f)-C z

variable {T : Datum} {z : ℂ} {H K : ℝ} {p : Polynomial ℂ}

theorem Datum.Simultaneous.admissible (h : T.Simultaneous z H K) (hp : T.Admissible z p) :
    PacketBound T.E z H K p := by
  rcases hp with ⟨F,d,hp,rfl⟩|⟨f,hf,rfl⟩
  · rcases hp with hp|hp|hp
    · exact h.packet hp
    · exact h.inert hp
    · exact h.primeFiber hp
  · exact h.polynomial hf

def RelativePackets {n : ℕ} (T : Datum) (v : Vec n) (z : ℂ) (H K : ℝ) (c : ℕ) : Prop :=
  ∀ (p : Polynomial ℂ), T.Admissible z p → ∀ (b : ℕ), p.natDegree ≤ b*c →
    ∀ (g : ℂ → Vec n), Equivariant T.E z g → ∀ x, p.eval x = 0 → g x = v →
      ∃ (J : CoeffField) (_ : NumberField J), T.E ≤ J ∧ Complex.I ∈ J ∧ z ∈ J ∧ x ∈ J ∧ (∀ i, v i ∈ J) ∧
        ∀ (F : CoeffField) [NumberField F], J ≤ F → ∀ y, p.eval y = 0 → g y = v →
          0 < mass (tuplePacket T.E F v z x y) ∧ H ≤ b * K * mass (tuplePacket T.E F v z x y)

theorem Datum.Simultaneous.relativePackets (h : T.Simultaneous z H K) {n d b c : ℕ} {v : Vec n}
    (hv : Locus.ArithmeticCost v d b) {H' K' : ℝ} (hH : H' ≤ H) (hK : 0 ≤ K) (hc : c*K ≤ K') :
    RelativePackets T v z H' K' c := by
  intro p hp t ht g hg x hx he
  obtain ⟨J,hJ,hE,hI,hz,hx,hv,hh⟩ := (h.admissible hp).preserving hv hg hx he
  refine ⟨J,hJ,hE,hI,hz,hx,hv,fun F hF hF' y hy he => ?_⟩
  obtain ⟨hm,hb⟩ := hh F hF' y hy he
  refine ⟨hm,(hH.trans hb).trans (mul_le_mul_of_nonneg_right ?_ hm.le)⟩
  calc
    _ ≤ ((t:ℝ)*c)*K := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hK
    _ = (t:ℝ)*(c*K) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
