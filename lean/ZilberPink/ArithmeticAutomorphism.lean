import ZilberPink.ComplexRational

/-!
# Complex automorphisms over the algebraic numbers

A transcendental number stays transcendental over the algebraic
numbers. Translation by one on a transcendence basis containing
it gives an infinite orbit under automorphisms fixing that field.
-/

namespace ZilberPink

/-- Field automorphisms fixing every algebraic number. -/
abbrev ArithmeticAut := ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ

theorem ArithmeticAut.fix (σ : ArithmeticAut) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    σ x = x :=
  σ.commutes ⟨x, mem_algebraicClosure_iff.mpr hx⟩

theorem algebraic_of_finite_orbit {x : ℂ}
    (h : (Set.range (fun σ : ArithmeticAut => σ x)).Finite) : IsAlgebraic ℚ x := by
  by_contra ht
  have ht' : Transcendental (algebraicClosure ℚ ℂ) x :=
    (show Transcendental ℚ x from ht).algebraicClosure
  obtain ⟨σ, hσ⟩ := exists_complex_algAut_translate ht'
  have hn (n : ℕ) : (σ ^ n) x = x + (n : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_add, map_one, ih,
        Nat.cast_succ, add_assoc]
  have hi : Function.Injective (fun n : ℕ => x + (n : ℂ)) :=
    fun _ _ he => Nat.cast_injective (add_left_cancel he)
  apply Set.infinite_range_of_injective hi
  refine h.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨σ ^ n, hn n⟩

end ZilberPink
