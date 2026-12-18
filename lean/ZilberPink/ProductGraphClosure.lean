import Mathlib.RingTheory.Nullstellensatz
import ZilberPink.WordTuple

/-!
# The invertible part of a matrix product graph

Points in the affine closure with invertible factors belong
to the actual graph. This lets an arc lift in the closure
supply group-valued factors.
-/

namespace ZilberPink.Coordinates.MatrixWords.ProductGraph

open MvPolynomial Set

variable {r n : ℕ} {G : Fin n → Set (Mat r)} {x : Index r n → ℂ}

/-- Reading the product uses only polynomial operations. -/
private theorem eval_graph (y : Index r n → ℂ) (t : Index r n) :
    MvPolynomial.eval y (graph (factors (X : Index r n → MvPolynomial _ ℂ)) t) =
      graph (factors y) t := by
  have he := congrFun (graph_map (MvPolynomial.eval y) (factors X)) t
  have ht : (fun i => (factors X i).map (MvPolynomial.eval y)) = factors y := by
    ext i s u
    exact eval_X _
  rw [ht] at he
  exact he

theorem mem_of_invertible (hg : ∀ i, RationalGroup (G i))
    (h : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (locus G)))
    (hd : ∀ i, (factors x i).det ≠ 0) :
    (∀ i, factors x i ∈ G i) ∧ (List.ofFn (factors x)).prod = result x := by
  have hc (p : MvPolynomial (Index r n) ℂ)
      (hp : ∀ T : Fin n → Mat r, (∀ i, T i ∈ G i) → MvPolynomial.eval (graph T) p = 0) :
      MvPolynomial.eval x p = 0 := h p (fun _ ⟨T, hT, he⟩ => he ▸ hp T hT)
  constructor
  · intro i
    obtain ⟨E, he⟩ := (hg i).equations
    rw [he]
    refine ⟨hd i, fun p hp => ?_⟩
    let q := rename (fun ij : Fin r × Fin r => (Sum.inl (i, ij) : Index r n))
      (map (algebraMap ℚ ℂ) p)
    have hq (y : Index r n → ℂ) : MvPolynomial.eval y q =
        eval₂ (algebraMap ℚ ℂ) (fun ij => factors y i ij.1 ij.2) p := by
      unfold q
      rw [eval_rename, eval_map]
      rfl
    rw [← hq]
    apply hc
    intro T ht
    rw [hq]
    exact (he ▸ ht i).2 p hp
  · ext s t
    let j : Index r n := .inr (s, t)
    let q : MvPolynomial (Index r n) ℂ := graph (factors X) j - X j
    have hq (y : Index r n → ℂ) : MvPolynomial.eval y q = graph (factors y) j - y j := by
      simp only [q, map_sub, eval_graph, eval_X]
    have hz : MvPolynomial.eval x q = 0 := by
      apply hc
      intro T _
      rw [hq, show factors (graph T) = T from rfl, sub_self]
    rw [hq, sub_eq_zero] at hz
    exact hz

end ZilberPink.Coordinates.MatrixWords.ProductGraph
