import ZilberPink.DiskHeightField
import ZilberPink.DiskHeightNumber
import ZilberPink.DiskHeightDifference

/-!
# Recovering archimedean test averages from joint heights
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open MeasureTheory Filter FunctionField
variable [CommRing R] {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]
    {P : Distribution n} (A : System P L) (φ : R →+* L)

variable (D : Difference R)

theorem finite_cancel (v : Option (ZPoly n)) : finitePart A φ D.num v = finitePart A φ D.den v := by
  refine Finset.sum_congr rfl fun i _ => D.cancels _ ?_
  change (A.val v).value i (φ 2) ≤ 1
  rw [show (2:R) = 1+1 by norm_num,map_add,map_one]
  simpa only [map_one,max_self] using (A.val v).nonarch i 1 1

def test (z : Vec n) := ∑ i, D.value (fun x => ‖A.σ z i (φ x)‖)

theorem test_eq (z : Vec n) : test A φ D z = archPart A φ D.num z - archPart A φ D.den z :=
  Finset.sum_sub_distrib _ _

theorem test_integrable [FiniteDimensional (K n) L] : Integrable (test A φ D) P.μ := by
  rw [funext (test_eq A φ D)]
  exact (arch_integrable A φ _).sub (arch_integrable A φ _)

theorem height_difference [FiniteDimensional (K n) L] :
    height A φ D.num - height A φ D.den = (∫ z, test A φ D z ∂P.μ) / Module.finrank (K n) L := by
  simp only [test_eq,integral_sub (arch_integrable A φ _) (arch_integrable A φ _)]
  unfold height
  simp only [finite_cancel A φ D]
  ring

open scoped NumberField
theorem arithmetic_difference {F : CoeffField} [NumberField F] (ψ : R →+* F) :
    arithmetic ψ D.num - arithmetic ψ D.den = avg (fun σ : F →+* ℂ => D.value (fun x => ‖σ (ψ x)‖)) := by
  have he (v : NumberField.FinitePlace F) : D.num.value (fun x => v (ψ x)) = D.den.value (fun x => v (ψ x)) := by
    refine D.cancels _ ?_
    change v (ψ 2) ≤ 1
    rw [show (2:R) = 1+1 by norm_num,map_add,map_one]
    simpa only [map_one,max_self] using (map_add_le_max v 1 1)
  unfold arithmetic avg
  simp only [he,Difference.value,Finset.sum_sub_distrib,Nat.card_eq_fintype_card,NumberField.Embeddings.card]
  ring

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
