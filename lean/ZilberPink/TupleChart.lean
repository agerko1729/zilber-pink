import ZilberPink.ImplicitRoot
import ZilberPink.RelationExtension
import ZilberPink.TupleChartBase

/-!
# A smooth chart at the generic point of its relation locus

Every complex tuple admits local holomorphic coordinates on the locus
of all its polynomial relations over the algebraic numbers. In the
dependent case a simple root supplies the graph. The equation and its
nonzero derivative are recorded to allow implicit differentiation.
-/

namespace ZilberPink.Specialization

open Coordinates Filter
open scoped Topology

variable {n : ℕ}

theorem free_or_graph (z : ℂ) (x : Vec n) :
    Free z x ∨ ∃ f : Vec n → ℂ, AnalyticAt ℂ f x ∧ f x = z ∧ OnGraph z x f ∧
      ∃ p : Polynomial (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)),
        p.eval₂ (value x) z = 0 ∧ p.derivative.eval₂ (value x) z ≠ 0 := by
  rcases cons_relations z x with h | ⟨p, hp, hl, hd, he⟩
  · exact Or.inl h
  obtain ⟨f, hf, h₀, hr⟩ := exists_analytic_root p hp hd
  refine Or.inr ⟨f, hf, h₀, ?_, p, hp, hd⟩
  have hc : ContinuousAt (fun t : ℂ × Vec n => value t.2 p.leadingCoeff) (z, x) :=
    ((continuous_value _).comp continuous_snd).continuousAt
  filter_upwards [hr, hc.eventually_ne hl] with t ht hn
  exact (he t.1 t.2 hn).trans (and_congr_right fun _ => ht)

/-- No regularity of a larger ambient variety is required. The
tuple is smooth in the locus defined by its own relations. -/
theorem exists_chart (x : Vec n) : ∃ d, Nonempty (Chart x d) := by
  induction n with
  | zero => exact ⟨0, ⟨Chart.empty x⟩⟩
  | succ n ih =>
    obtain ⟨d, ⟨c⟩⟩ := ih (Fin.tail x)
    rw [← Fin.cons_self_tail x]
    rcases free_or_graph (x 0) (Fin.tail x) with h | ⟨f, ha, h₀, hf, _⟩
    · exact ⟨d + 1, ⟨c.free h⟩⟩
    · exact ⟨d, ⟨c.graph ha h₀ hf⟩⟩

end ZilberPink.Specialization
