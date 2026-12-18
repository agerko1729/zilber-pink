import ZilberPink.WordPolynomial

/-!
# Products of split tori as projections of affine zero sets

The graph uses the variables for the matrix entries in addition
to the parameter and inverse variables. The number and maximum
degree of its equations are independent of the chosen bases.
-/

namespace ZilberPink.Coordinates.MatrixWords

open MvPolynomial

abbrev Parameters (n : ℕ) := Fin n × Pair
abbrev Entries (r : ℕ) := Fin r × Fin r
abbrev GraphIndex (n r : ℕ) := (Fin n × Bool) ⊕ Entries r

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) {α : Type} (A : α → Mat r) (l : List α)

/-- One inverse equation per parameter and one equation per output entry. -/
noncomputable def graphEquation : GraphIndex l.length r →
    MvPolynomial (Parameters l.length ⊕ Entries r) ℂ
  | .inl (n, j) => X (.inl (n, j, false)) * X (.inl (n, j, true)) - 1
  | .inr ij => X (.inr ij) - wordEntry w a A l (fun n p => .inl (n, p)) ij.1 ij.2

theorem degree_graphEquation (k : GraphIndex l.length r) :
    (graphEquation w a A l k).totalDegree ≤ max 2 (l.length * characterDegree w a) := by
  rcases k with ⟨n, j⟩ | ij
  · rw [graphEquation]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_mul _ _).trans (by simp)
  · rw [graphEquation]
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (degree_wordEntry w a A l _ _ _).trans (le_max_right _ _)

def output {n : ℕ} (x : Parameters n ⊕ Entries r → ℂ) : Mat r :=
  fun s t => x (.inr (s, t))

private theorem eval_graphEquation (x : Parameters l.length ⊕ Entries r → ℂ) :
    (∀ k, MvPolynomial.eval x (graphEquation w a A l k) = 0) ↔
      (∀ n, InversePair (fun p => x (.inl (n, p)))) ∧
        value w a A l (fun n p => x (.inl (n, p))) = output x := by
  let i : Fin l.length → Pair → Parameters l.length ⊕ Entries r := fun n p => .inl (n, p)
  have hp (n : Fin l.length) (j : Bool) :
      MvPolynomial.eval x (graphEquation w a A l (.inl (n, j))) = 0 ↔
        x (.inl (n, j, false)) * x (.inl (n, j, true)) = 1 := by
    simp only [graphEquation, map_sub, map_mul, map_one, eval_X, sub_eq_zero]
  have he (h : ∀ n, InversePair (x ∘ i n)) (s t : Fin r) :
      MvPolynomial.eval x (graphEquation w a A l (.inr (s, t))) = 0 ↔
        output x s t = value w a A l (fun n => x ∘ i n) s t := by
    simp only [graphEquation, map_sub, eval_X, sub_eq_zero]
    exact iff_of_eq (congrArg (fun z => output x s t = z) (eval_wordEntry w a A l i x h s t))
  constructor
  · intro H
    have hi : ∀ n, InversePair (x ∘ i n) := fun n j => (hp n j).mp (H _)
    refine ⟨hi, funext fun s => funext fun t => ?_⟩
    exact ((he hi s t).mp (H _)).symm
  · rintro ⟨hi, H⟩ (⟨n, j⟩ | ⟨s, t⟩)
    · exact (hp n j).mpr (hi n j)
    · exact (he hi s t).mpr (congrFun (congrFun H.symm s) t)

theorem mem_word_iff_graph (T : Mat r) :
    T ∈ word (fun b => splitTorus w a (A b)) l ↔
      ∃ x : Parameters l.length ⊕ Entries r → ℂ,
        (∀ k, MvPolynomial.eval x (graphEquation w a A l k) = 0) ∧ output x = T := by
  rw [mem_word_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    let x := Sum.elim (fun np : Parameters l.length => y np.1 np.2)
      (fun ij : Entries r => T ij.1 ij.2)
    exact ⟨x, (eval_graphEquation w a A l x).mpr ⟨hy, he⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (eval_graphEquation w a A l x).mp hx⟩

end ZilberPink.Coordinates.MatrixWords
