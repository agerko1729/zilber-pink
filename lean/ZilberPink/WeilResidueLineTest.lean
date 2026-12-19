import ZilberPink.WeilTraceNearby
import ZilberPink.ArithmeticLineAction
import ZilberPink.AAHOrder

/-!
# Nearby Hodge characters in the arithmetic marking

The comparison set is finite without any arithmetic premise.
It contains the actual integer character.
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Energy.Characters
noncomputable section

variable {P : Finset ℂ} (x : Space P) {r : ℕ} (V : Variation (model P) r)

def nearHodgeTraces (r : ℕ) : Set ((model P).Loops x → ℤ) :=
  (fun χ => χ ∘ planeLoops x) '' (Plane.mk P (planePoint x)).nearHodge r

theorem finite_nearHodgeTraces (r : ℕ) : (nearHodgeTraces x r).Finite :=
  ((Plane.mk P (planePoint x)).finite_nearHodge r).image _

theorem planeLoops_matrix (g : (model P).Loops x) :
    V.loopMatrices (classicalLine P) (planePoint x) (planeLoops x g) = V.piMatrices ((model P).point x) g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rfl

theorem mem_nearHodgeTraces : (fun g => (V.integerPiMatrices x g).trace) ∈ nearHodgeTraces x r := by
  obtain ⟨χ,hχ⟩ := V.loopMatrices_integral_trace (classicalLine P) (planePoint x)
  refine ⟨χ,(Plane.mk P (planePoint x)).mem_nearHodge V hχ,?_⟩
  funext g
  apply Int.cast_injective (α := ℂ)
  change (χ (planeLoops x g) : ℂ) = (Int.castRingHom ℂ) (V.integerPiMatrices x g).trace
  rw [← hχ,planeLoops_matrix,AddMonoidHom.map_trace,V.integerPiMatrices_cast]

end
end ZilberPink.Coordinates.AffineLine
