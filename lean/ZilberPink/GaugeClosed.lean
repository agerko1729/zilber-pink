import ZilberPink.GaugeEquations

/-!
# Arbitrary intersections of polynomial equalities
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open AffineTest
variable {I : Type}

def ClosedEquations (U : (I → ℂ) → Prop) :=
  ∃ S : Set (Poly I), ∀ x, U x ↔ ∀ q ∈ S, MvPolynomial.eval x q = 0

namespace ClosedEquations

variable {U V : (I → ℂ) → Prop}

theorem congr (h : ClosedEquations U) (he : ∀ x, U x ↔ V x) : ClosedEquations V := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,fun x => (he x).symm.trans (hs x)⟩

theorem eq {f g : (I → ℂ) → ℂ} (hf : Expression f) (hg : Expression g) :
    ClosedEquations (fun x => f x = g x) := by
  obtain ⟨q,hq⟩ := hf.sub hg
  exact ⟨{q},fun x => by simp only [mem_singleton_iff,forall_eq,← hq,sub_eq_zero]⟩

theorem all {J : Sort*} {T : J → (I → ℂ) → Prop} (h : ∀ j, ClosedEquations (T j)) :
    ClosedEquations (fun x => ∀ j, T j x) := by
  choose S hS using h
  refine ⟨{q | ∃ j, q ∈ S j},fun x => ⟨?_,?_⟩⟩
  · rintro ht q ⟨j,hj⟩
    exact (hS j x).mp (ht j) q hj
  exact fun ht j => (hS j x).mpr fun q hq => ht q ⟨j,hq⟩

theorem both (h : ClosedEquations U) (k : ClosedEquations V) : ClosedEquations (fun x => U x ∧ V x) := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := k
  refine ⟨S ∪ T,fun x => ?_⟩
  change U x ∧ V x ↔ _
  rw [hs,ht]
  exact ⟨fun h q hq => hq.elim (h.1 q) (h.2 q),fun h =>
    ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩

theorem test [Finite I] (h : ClosedEquations U) : Test {x | U x} := by
  obtain ⟨S,hs⟩ := h
  have he (x) : U x ↔ ∀ q : S, MvPolynomial.eval x q.val = 0 := by
    rw [hs]
    exact ⟨fun h q => h q.val q.property,fun h q hq => h ⟨q,hq⟩⟩
  simp_rw [he]
  exact equations (fun q => ⟨q.val,fun _ => rfl⟩) fun _ => Expression.const 0

end ClosedEquations

end GaugeDescent
end
end ZilberPink.Coordinates
