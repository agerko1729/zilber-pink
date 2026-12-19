import ZilberPink.CharacterTraceRing
import ZilberPink.CharacterVariation

/-!
# Using the actual integral loop matrices
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Coordinates.AffineLine

variable (X : Plane) {r : ℕ} (V : Variation (model X.P) r)

theorem integral_character {χ : X.G → ℤ}
    (h : Realizes χ (V.loopMatrices (classicalLine X.P) X.w)) : TraceOver X r χ := by
  let ρ := V.loopMatrices (classicalLine X.P) X.w
  let k : Matrix (Fin r) (Fin r) ℤ →+* Mat r := (algebraMap ℤ ℂ).mapMatrix
  have hi : Injective k := fun A B he => Matrix.ext fun i j =>
    Int.cast_injective (congrArg (fun T : Mat r => T i j) he)
  have hh (a : X.G) : ∃ J, k J = ρ a := V.loopMatrices_integral _ _ _
  choose J hJ using hh
  let σ : X.G →* Matrix (Fin r) (Fin r) ℤ :=
    { toFun := J
      map_one' := hi (by rw [hJ,map_one,map_one])
      map_mul' := fun a b => hi (by rw [hJ,map_mul,map_mul,hJ,hJ]) }
  refine ⟨σ,fun a => Int.cast_injective (α := ℂ) ?_⟩
  change (algebraMap ℤ ℂ) (J a).trace = _
  rw [AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,hJ]
  exact h.tr a

end
end ZilberPink.Energy.Characters
