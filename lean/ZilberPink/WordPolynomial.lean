import ZilberPink.MatrixWords
import ZilberPink.SplitTorus

/-!
# A polynomial parametrization of products of split tori

Each factor uses two torus variables and two inverse variables.
The degree bound for the entries is independent of the bases.
-/

namespace ZilberPink.Coordinates.MatrixWords

open MvPolynomial

variable {r : ℕ} {σ : Type}

/-- The first bit selects the parameter, the second its inverse. -/
abbrev Pair := Bool × Bool

def InversePair (x : Pair → ℂ) : Prop :=
  ∀ j, x (j, false) * x (j, true) = 1

private noncomputable def factor (i : Pair → σ) (j : Bool) : ℤ → MvPolynomial σ ℂ
  | .ofNat n => X (i (j, false)) ^ n
  | .negSucc n => X (i (j, true)) ^ (n + 1)

private theorem degree_factor (i : Pair → σ) (j : Bool) (d : ℤ) :
    (factor i j d).totalDegree = d.natAbs := by
  cases d <;> simp [factor, totalDegree_X_pow]

private theorem eval_factor (i : Pair → σ) (j : Bool) (d : ℤ) (x : σ → ℂ)
    (h : InversePair (x ∘ i)) :
    MvPolynomial.eval x (factor i j d) = x (i (j, false)) ^ d := by
  have he : x (i (j, true)) = (x (i (j, false)))⁻¹ := eq_inv_of_mul_eq_one_right (h j)
  cases d <;> simp [factor, he, inv_pow]

variable (w : ℤ) (a : Fin r → ℤ)

/-- Largest total degree of a single character after inserting inverse variables. -/
def characterDegree : ℕ :=
  Finset.univ.sup (fun k => (a k).natAbs + (w - a k).natAbs)

private noncomputable def opEntry (B : Mat r) (i : Pair → σ) (s t : Fin r) :
    MvPolynomial σ ℂ :=
  ∑ k, factor i false (a k) * factor i true (w - a k) * C (B s k * B⁻¹ k t)

private theorem degree_opEntry (B : Mat r) (i : Pair → σ) (s t : Fin r) :
    (opEntry w a B i s t).totalDegree ≤ characterDegree w a := by
  apply totalDegree_finsetSum_le
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  refine (totalDegree_mul _ _).trans ?_
  rw [degree_factor, degree_factor]
  exact Finset.le_sup (f := fun k => (a k).natAbs + (w - a k).natAbs) (Finset.mem_univ k)

private theorem eval_opEntry (B : Mat r) (i : Pair → σ) (s t : Fin r) (x : σ → ℂ)
    (h : InversePair (x ∘ i)) :
    MvPolynomial.eval x (opEntry w a B i s t) =
      splitOperator w a B (x (i (false, false))) (x (i (true, false))) s t := by
  change _ = SplitAnalytic.op a B
    (fun p => x (i (false, false)) ^ p * x (i (true, false)) ^ (w - p)) s t
  rw [SplitAnalytic.op_entry]
  simp only [opEntry, map_sum, map_mul, eval_C, eval_factor _ _ _ _ h]

variable {α : Type} (A : α → Mat r)

/-- The ordered product, entry by entry, in any ambient variable set. -/
noncomputable def wordEntry : (l : List α) → (Fin l.length → Pair → σ) →
    Fin r → Fin r → MvPolynomial σ ℂ
  | [], _, s, t => C ((1 : Mat r) s t)
  | b :: l, i, s, t => ∑ k, opEntry w a (A b) (i 0) s k *
      wordEntry l (Fin.tail i) k t

theorem degree_wordEntry (l : List α) (i : Fin l.length → Pair → σ) (s t : Fin r) :
    (wordEntry w a A l i s t).totalDegree ≤ l.length * characterDegree w a := by
  induction l generalizing s with
  | nil => simp [wordEntry]
  | cons b l ih =>
    rw [wordEntry]
    apply totalDegree_finsetSum_le
    intro k _
    refine (totalDegree_mul _ _).trans ?_
    change _ ≤ (l.length + 1) * characterDegree w a
    rw [Nat.succ_mul, add_comm (l.length * _)]
    exact add_le_add (degree_opEntry w a (A b) (i 0) s k) (ih (Fin.tail i) k)

/-- Complex points of the word parametrization before imposing the inverse equations. -/
noncomputable def value : (l : List α) → (Fin l.length → Pair → ℂ) → Mat r
  | [], _ => 1
  | b :: l, x => splitOperator w a (A b) (x 0 (false, false)) (x 0 (true, false)) *
      value l (Fin.tail x)

theorem eval_wordEntry (l : List α) (i : Fin l.length → Pair → σ) (x : σ → ℂ)
    (h : ∀ n, InversePair (x ∘ i n)) (s t : Fin r) :
    MvPolynomial.eval x (wordEntry w a A l i s t) =
      value w a A l (fun n => x ∘ i n) s t := by
  induction l generalizing s with
  | nil => simp [value, wordEntry]
  | cons b l ih =>
    rw [wordEntry, value, Matrix.mul_apply, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, eval_opEntry w a _ _ _ _ x (h 0), ih (Fin.tail i) (fun n => h n.succ) k]
    rfl

private theorem pair_nonzero {x : Pair → ℂ} (h : InversePair x) (j : Bool) :
    x (j, false) ≠ 0 := by
  intro he
  simpa [he] using h j

theorem mem_word_iff (l : List α) (T : Mat r) :
    T ∈ word (fun b => splitTorus w a (A b)) l ↔
      ∃ x : Fin l.length → Pair → ℂ, (∀ n, InversePair (x n)) ∧ value w a A l x = T := by
  induction l generalizing T with
  | nil =>
    simp only [word, Set.mem_singleton_iff, value]
    exact ⟨fun ht => ⟨Fin.elim0, fun n => Fin.elim0 n, ht.symm⟩, fun ⟨_, _, ht⟩ => ht.symm⟩
  | cons b l ih =>
    constructor
    · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, Y, hY, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (ih Y).mp hY
      let q : Pair → ℂ := fun ij =>
        let z := if ij.1 then v else u
        if ij.2 then z⁻¹ else z
      refine ⟨Fin.cons q x, ?_, ?_⟩
      · intro n
        refine Fin.cases ?_ (fun k => ?_) n
        · intro j
          cases j <;> simp [q, hu, hv]
        · simpa using hx k
      · simp [value, q]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, _, pair_nonzero (hx 0) false, pair_nonzero (hx 0) true, rfl⟩,
        _, (ih _).mpr ⟨Fin.tail x, fun n => hx n.succ, rfl⟩, rfl⟩

end ZilberPink.Coordinates.MatrixWords
