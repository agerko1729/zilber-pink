import ZilberPink.AZClosure
import ZilberPink.AZSpecialization
import ZilberPink.AZBracketGroup
import ZilberPink.AZCosets

/-!
# A coset bound over any characteristic-zero field

A tuple violating the complex bound would furnish
finitely many polynomial separators. Specialization
preserves their values at the tested ratios and their
vanishing on the whole integral family.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Set Arithmetic MvPolynomial

variable {r s : ℕ} (E : IntegralEmbedding (r*r) s) {H : Set (Mat s)}
    {I K : Type*} [Field K] [CharZero K]

theorem exists_coset_bound_field (hH : RationalGroup H) (hl : lie E.bracketGroup ⊆ lie H)
    (R : I → Square ℤ s) (hR : ∀ A ∈ H, InClosure ℂ (range fun j => (R j).map (Int.castRingHom ℂ)) A)
    {S : Set (Square K s)} (hS : range (fun j => (R j).map (Int.castRingHom K)) ⊆ S) :
    ∃ k : ℕ, ∀ A B : Fin k → Square K s, (∀ i, E.PreservesBracket (A i)) → (∀ i, B i * A i = 1) →
      ∃ i j, i ≠ j ∧ InClosure K S (B i * A j) ∧ InClosure K S (B j * A i) := by
  obtain ⟨k,hk⟩ := E.rational_bracketGroup.exists_coset_bound hH hl
  refine ⟨k, fun A B ha hb => ?_⟩
  let J := {ij : Fin k × Fin k // ¬ InClosure K S (B ij.1 * A ij.2)}
  have he (t : J) : ∃ p : MvPolynomial (Fin (s*s)) K,
      (∀ T ∈ S, eval (entries T) p = 0) ∧ eval (entries (B t.val.1 * A t.val.2)) p ≠ 0 := by
    have ht := t.property
    rw [inClosure_iff_entries] at ht
    push Not at ht
    exact ht
  choose p hp hn using he
  let P : Bool × Fin k → Square K s := fun t => if t.1 then A t.2 else B t.2
  obtain ⟨M,q,h₁,h₂,h₃,h₄⟩ := specialize_separators E P (fun t : J => (false,t.val.1))
    (fun t : J => (true,t.val.2)) p hn
  let X := fun i => M (true,i)
  let Y := fun i => M (false,i)
  have hy (i) : Y i * X i = 1 := h₁ (false,i) (true,i) (hb i)
  have hx (i) : X i ∈ E.bracketGroup := by
    refine ⟨?_, h₂ (true,i) (ha i)⟩
    have ht := congrArg Matrix.det (hy i)
    rw [Matrix.det_mul, Matrix.det_one] at ht
    exact right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  have hu (i j) (hm : Y i * X j ∈ H) : InClosure K S (B i * A j) := by
    by_contra hh
    let t : J := ⟨(i,j),hh⟩
    apply h₄ t
    apply inClosure_iff_entries.mp (hR _ hm) (q t)
    rintro _ ⟨v,rfl⟩
    exact h₃ t (R v) (hp t _ (hS (mem_range_self v)))
  obtain ⟨i,j,hij,hi,hj⟩ := hk X Y hx hy
  exact ⟨i,j,hij,hu i j hi,hu j i hj⟩

end ZilberPink.Coordinates.IntegralEmbedding
