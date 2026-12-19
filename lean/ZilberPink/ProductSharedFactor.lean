import ZilberPink.ProductDenseDrops
import ZilberPink.ABZPowers
import ZilberPink.FFBlockQuotient
import ZilberPink.FFFrozen

/-!
# The same constant fiber in every dimension comparison
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation

open ModelObj
variable {B : ModelObj} {w : ℤ} (V C : WeightedVariation B.M w) (z : B.X)

def constantOn (D : ModelObj) := pullback (D.M.regular_const B.M z) C

def sharedPower (n : ℕ) : WeightedVariation (origin.power B n).M w :=
  (origin.joint B V n).plus (C.constantOn z (origin.power B n))

/-- At step n+1, keep the constant fiber and forget either the new
moving slot or the n old moving slots. -/
theorem shared_quotients (n : ℕ) :
    (V.sharedPower C z (n+1)).V.LocalHodgeQuotient
      ((V.sharedPower C z n).V.pullback ((origin.power B n).M.regular_fst B.M)) ∧
    (V.sharedPower C z (n+1)).V.LocalHodgeQuotient
      ((V.plus (C.freeze z)).V.pullback ((origin.power B n).M.regular_snd B.M)) := by
  let A := origin.power B n
  let P := pullback (A.M.regular_fst B.M) (origin.joint B V n)
  let Q := pullback (A.M.regular_snd B.M) V
  let K := C.constantOn z (A.product B)
  have he : V.sharedPower C z (n+1) = (Q.plus P).plus K :=
    congrArg (fun E => E.plus K) (origin.joint_succ B V n)
  rw [he]
  change ((Q.plus P).plus K).V.LocalHodgeQuotient (P.plus K).V ∧
    ((Q.plus P).plus K).V.LocalHodgeQuotient (Q.plus K).V
  have h := Variation.LocalHodgeQuotient.refl K.V
  exact ⟨quotient_plus (U := Q.plus P) (U' := P)
      (Q.V.directSum_quotient_right P.V (Q.weight.trans P.weight.symm)) h,
    quotient_plus (U := Q.plus P) (U' := Q)
      (Q.V.directSum_quotient_left P.V (Q.weight.trans P.weight.symm)) h⟩

theorem denseDrop_sharedPower (h : (V.plus (C.freeze z)).V.DenseDrop 1) (n : ℕ) :
    (V.sharedPower C z n).V.DenseDrop n := by
  induction n with
  | zero => exact Variation.denseDrop_zero _
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := V.shared_quotients C z n
    exact ih.product h h₁.representation h₂.representation

end WeightedVariation
end
end ZilberPink.Coordinates
