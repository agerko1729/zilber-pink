import ZilberPink.ParameterRootSpace
import ZilberPink.CharacterArithmeticCurve

/-!
# A polynomial precision budget for the component of the simultaneous root cover
-/

/-!
## Bounding the simultaneous deletions without a common field for the roots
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

/-! ## Precision for the root cover -/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

def sizeBound (n k : ℕ) := k+n*branchDegree k
def spanBound (k : ℕ) := branchCost k + pairCost (branchCost k) (branchCost k)
def motionBound (n k : ℕ) := 2*((k+k)*k+k*(1+spanBound k+64*(sizeBound n k+2)^2))
def budget (q r n k : ℕ) := 1+q+r+sizeBound n k+k^n+spanBound k+4*k+motionBound n k

variable {k q r n d a : ℕ}

private theorem log_two_bound : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem span_bound (k : ℕ) : parameterHeight (branchCost k) (branchCost k) ≤ spanBound k := by
  unfold parameterHeight
  refine (mul_le_of_le_one_right (by positivity) log_two_bound).trans ?_
  exact_mod_cast (show max (branchCost k) (pairCost (branchCost k) (branchCost k)) ≤ spanBound k by
    unfold spanBound
    omega)

theorem motion_bound (ha : a ≤ sizeBound n k) :
    heightCost a k (parameterHeight (branchCost k) (branchCost k)) (fieldHeight k) ≤ motionBound n k := by
  have hb : fieldHeight k ≤ ((k+k)*k:ℕ) :=
    mul_le_of_le_one_right (by positivity) log_two_bound
  have ht := span_bound k
  unfold heightCost radiusCost motionBound
  push_cast at hb ⊢
  gcongr

theorem sufficient {E : ℝ} (ha : a ≤ sizeBound n k) (hd : d ≤ k^n) (he : E ≤ k) (hi : E⁻¹ ≤ k) :
    let t := parameterHeight (branchCost k) (branchCost k)
    heightCost a k t (fieldHeight k) + q ≤ budget q r n k ∧
      Characters.Bounds r q a d t E (budget q r n k) := by
  have hb := motion_bound ha
  have ht := span_bound k
  have hr : (a:ℝ) ≤ sizeBound n k := by exact_mod_cast ha
  have hv : (d:ℝ) ≤ (k^n:ℕ) := by exact_mod_cast hd
  simp only [budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · linarith only [hb,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) (sizeBound n k),
      Nat.cast_nonneg (α := ℝ) (k^n),Nat.cast_nonneg (α := ℝ) (spanBound k),Nat.cast_nonneg (α := ℝ) k]
  constructor <;> linarith only [he,hi,ht,hr,hv,Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) r,
    Nat.cast_nonneg (α := ℝ) (sizeBound n k),Nat.cast_nonneg (α := ℝ) (k^n),
    Nat.cast_nonneg (α := ℝ) (spanBound k),Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) (motionBound n k)]

end Equation
end
end ZilberPink.Energy.Characters
