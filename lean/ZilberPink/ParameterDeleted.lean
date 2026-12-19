import ZilberPink.ParameterRootSpace

/-!
# Bounding the simultaneous deletions without a common field for the roots
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

variable {n k : ℕ}
def deleted (p : Fin n → Poly) (T : Finset ℂ) :=
  T ∪ Finset.univ.biUnion (fun i => branchValues (p i))

def system (p : Fin n → Poly) (T : Finset ℂ)
    (hd : ∀ i, 0 < (p i).natDegree) (hs : ∀ i, (p i).discr ≠ 0) : System (deleted p T) n :=
  ⟨p,hd,hs,fun i _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩)⟩

theorem deleted_bound {p : Fin n → Poly} {T : Finset ℂ}
    (hp : ∀ i, SmallEquation k (p i)) (hT : ∀ z ∈ T, Clearing k k z) :
    (deleted p T).card ≤ T.card+n*branchDegree k ∧
      ∀ z ∈ deleted p T, Clearing (branchCost k) (branchCost k) z := by
  constructor
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i).branch.1
  intro z h
  rcases Finset.mem_union.mp h with h | h
  · have hx : k ≤ branchCost k := by unfold branchCost; omega
    exact (hT z h).mono hx hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  exact (hp i).branch.2 z hi

end Equation
end
end ZilberPink.Energy.Characters
