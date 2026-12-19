import ZilberPink.AZBracketTest
import ZilberPink.AZReduction

/-!
# Specialization of matrix separators

The chosen nonzero values stay nonzero because their
inverses are included in the algebra. Vanishing on
all of the integral matrices is preserved at once.
-/

namespace ZilberPink.Arithmetic

open MvPolynomial Coordinates

variable {s r : ℕ}

private theorem eval_map_entries {L F : Type*} [CommRing L] [CommRing F] (f : L →+* F)
    (T : Square L s) (p : MvPolynomial (Fin (s*s)) L) :
    eval (entries (T.map f)) (p.map f) = f (eval (entries T) p) := by
  change eval (f ∘ entries T) _ = _
  rw [eval_map, ← eval₂_comp]

private theorem map_cast {L F : Type*} [CommRing L] [CommRing F] (f : L →+* F) (U : Square ℤ s) :
    (U.map (Int.castRingHom L)).map f = U.map (Int.castRingHom F) := by ext; simp

variable {K I J : Type*} [Field K] [CharZero K] [Finite I] [Finite J]

theorem specialize_separators (E : IntegralEmbedding (r*r) s) (M : I → Square K s)
    (a b : J → I) (p : J → MvPolynomial (Fin (s*s)) K)
    (hn : ∀ j, eval (entries (M (a j) * M (b j))) (p j) ≠ 0) :
    ∃ (A : I → Square ℂ s) (q : J → MvPolynomial (Fin (s*s)) ℂ),
      (∀ i j, M i * M j = 1 → A i * A j = 1) ∧
      (∀ i, E.PreservesBracket (M i) → E.PreservesBracket (A i)) ∧
      (∀ j (U : Square ℤ s), eval (entries (U.map (Int.castRingHom K))) (p j) = 0 →
        eval (entries (U.map (Int.castRingHom ℂ))) (q j) = 0) ∧
      (∀ j, eval (entries (A (a j) * A (b j))) (q j) ≠ 0) := by
  let v := fun j => eval (entries (M (a j) * M (b j))) (p j)
  obtain ⟨R,f,T,u,hT,hu,hv⟩ := exists_matrix_reduction M p (fun j => (v j)⁻¹)
  let l := R.val.toRingHom
  have hi : Function.Injective (fun B : Square R s => B.map l) :=
    fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  refine ⟨fun i => (T i).map f, fun j => (u j).map f, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have he : T i * T j = 1 := by
      apply hi
      dsimp only
      rw [Matrix.map_mul, hT, hT, Matrix.map_one _ l.map_zero l.map_one, h]
    change (T i).map f * (T j).map f = 1
    rw [← Matrix.map_mul, he, Matrix.map_one _ f.map_zero f.map_one]
  · intro i h
    refine (E.preservesBracket_iff _).mpr fun j => ?_
    have he : E.bracketTest (T i) j = 0 := by
      apply hi
      dsimp only
      rw [← E.bracketTest_map, hT, (E.preservesBracket_iff _).mp h j, Matrix.map_zero _ l.map_zero]
    change E.bracketTest ((T i).map f) j = 0
    rw [E.bracketTest_map, he, Matrix.map_zero _ f.map_zero]
  · intro j U h
    let X := U.map (Int.castRingHom R)
    have he : eval (entries X) (u j) = 0 := by
      apply Subtype.ext
      change l (eval (entries X) (u j)) = 0
      rw [← eval_map_entries, hu, show X.map l = _ from map_cast l U, h]
    change eval _ ((u j).map f) = 0
    rw [← map_cast f U, eval_map_entries, he, map_zero]
  · intro j
    let w := eval (entries (T (a j) * T (b j))) (u j)
    have he : l w = v j := by
      dsimp only [w, v]
      rw [← eval_map_entries, Matrix.map_mul, hT, hT, hu]
    let t : R := ⟨(v j)⁻¹, hv j⟩
    have ht : w * t = 1 := by
      apply Subtype.ext
      change l w * (v j)⁻¹ = 1
      rw [he, mul_inv_cancel₀ (hn j)]
    change eval (entries ((T (a j)).map f * (T (b j)).map f)) ((u j).map f) ≠ 0
    rw [← Matrix.map_mul, eval_map_entries]
    intro h
    change f w = 0 at h
    have ht' := congrArg f ht
    rw [map_mul, h, zero_mul, map_one] at ht'
    exact zero_ne_one ht'

end ZilberPink.Arithmetic
