import ZilberPink.ATStable
import ZilberPink.AKSpan

/-!
# The matrix tangent as a Lie algebra

The commutator of two left-invariant derivatives at the
identity differentiates in the commutator direction.
This polynomial calculation works in every characteristic.
-/

namespace ZilberPink.Arithmetic

open MvPolynomial

variable {K : Type*} [Field K] {r : ℕ}

private theorem exists_bracket_tests (A B : Square K r) (p : MvPolynomial (Fin (r*r)) K) :
    ∃ a b : MvPolynomial (Fin (r*r)) K,
      (∀ T : Square K r, eval (entries T) a = diffTest p (entries T) (entries (T * A))) ∧
      (∀ T : Square K r, eval (entries T) b = diffTest p (entries T) (entries (T * B))) ∧
      diffTest b (entries (1 : Square K r)) (entries A) -
        diffTest a (entries (1 : Square K r)) (entries B) =
        diffTest p (entries (1 : Square K r)) (entries (A * B - B * A)) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C 0, C 0, by simp, by simp, by simp only [diffTest_C, sub_self]⟩
  | add p q hp hq =>
    obtain ⟨a, b, ha, hb, he⟩ := hp
    obtain ⟨c, d, hc, hd, hf⟩ := hq
    refine ⟨a + c, b + d, fun T => ?_, fun T => ?_, ?_⟩
    · rw [map_add, diffTest_add, ha, hc]
    · rw [map_add, diffTest_add, hb, hd]
    · simp only [diffTest_add, ← he, ← hf]
      abel
  | mul_X p i hp =>
    obtain ⟨a, b, ha, hb, he⟩ := hp
    obtain ⟨c, hc, hc'⟩ := exists_entry_linear ((entry i).comp (LinearMap.mulRight K A))
    obtain ⟨d, hd, hd'⟩ := exists_entry_linear ((entry i).comp (LinearMap.mulRight K B))
    change ∀ T, eval (entries T) c = entries (T * A) i at hc
    change ∀ T, eval (entries T) d = entries (T * B) i at hd
    change ∀ T U, diffTest c (entries T) (entries U) = entries (U * A) i at hc'
    change ∀ T U, diffTest d (entries T) (entries U) = entries (U * B) i at hd'
    refine ⟨a * X i + p * c, b * X i + p * d, fun T => ?_, fun T => ?_, ?_⟩
    · simp only [map_add, map_mul, ha, hc, diffTest_mul, diffTest_X]
    · simp only [map_add, map_mul, hb, hd, diffTest_mul, diffTest_X]
    have hi : entries (A * B - B * A) i = entries (A * B) i - entries (B * A) i := rfl
    simp only [diffTest_add, diffTest_mul, diffTest_X, ha, hb, hc, hd, hc', hd', one_mul, hi, ← he]
    ring

variable {S : Set (Square K r)}

theorem Tangent.bracket {A B : Square K r} (ha : Tangent K S A) (hb : Tangent K S B)
    (hm : ∀ T ∈ S, ∀ U ∈ S, T * U ∈ S) : Tangent K S (A * B - B * A) := by
  refine tangent_iff_entries.mpr fun p hp => ?_
  obtain ⟨a, b, he, hf, hd⟩ := exists_bracket_tests A B p
  have hx := tangent_iff_entries.mp ha b (fun T ht => (hf T).trans (hb.translated (hm T ht) hp))
  have hy := tangent_iff_entries.mp hb a (fun T ht => (he T).trans (ha.translated (hm T ht) hp))
  rw [← hd, hx, hy, sub_self]

def matrixLie (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) : LieSubalgebra K (Square K r) where
  toSubmodule := matrixTangent S
  lie_mem' ha hb := Tangent.bracket ha hb hm

@[simp] theorem mem_matrixLie (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) {X : Square K r} :
    X ∈ matrixLie hm ↔ Tangent K S X := Iff.rfl

end ZilberPink.Arithmetic
