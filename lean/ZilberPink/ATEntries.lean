import ZilberPink.ATTest

/-!
# Zariski tangents via fixed matrix entries
-/

namespace ZilberPink.Arithmetic

open MvPolynomial

variable {K : Type*} [Field K] {I : Type*} [Fintype I] {r : ℕ}

theorem exists_entry_test (v : I → Square K r →ₗ[K] K) (p : MvPolynomial I K) :
    ∃ q : MvPolynomial (Fin (r * r)) K,
      (∀ A, eval (entries A) q = eval (fun i => v i A) p) ∧
      (∀ A B, diffTest q (entries A) (entries B) = diffTest p (fun i => v i A) (fun i => v i B)) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨f', hf, hf'⟩ := hf
    obtain ⟨g', hg, hg'⟩ := hg
    exact ⟨f' + g', by simp only [map_add, hf, hg, implies_true],
      by simp only [diffTest_add, hf', hg', implies_true]⟩
  | mul_X f i hf =>
    obtain ⟨f', hf, hf'⟩ := hf
    obtain ⟨q, hq, hq'⟩ := exists_entry_linear (v i)
    exact ⟨f' * q, by simp only [map_mul, eval_X, hf, hq, implies_true],
      by simp only [diffTest_mul, diffTest_X, eval_X, hf, hf', hq, hq', implies_true]⟩

theorem tangent_iff_entries {S : Set (Square K r)} {A : Square K r} :
    Tangent K S A ↔ ∀ p : MvPolynomial (Fin (r * r)) K, (∀ T ∈ S, eval (entries T) p = 0) →
      diffTest p (entries (1 : Square K r)) (entries A) = 0 := by
  constructor
  · intro h p hp
    exact h _ entry p hp
  intro h d v p hp
  obtain ⟨q, hq, hd⟩ := exists_entry_test v p
  exact (hd 1 A).symm.trans (h q (fun T ht => (hq T).trans (hp T ht)))

end ZilberPink.Arithmetic
