import ZilberPink.IsogenyHeightPlan
import ZilberPink.IsogenyHeightCost
import ZilberPink.LegendreModularOrbits

/-!
# The two-parameter determinant condition

Only non-CM parameters with a rational period match are tested.
The uniform determinant estimate is an arithmetic hypothesis.
The discriminant estimate at CM points is unconditional.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors
variable {I : Type}

/-- A polynomial bound for the minimum positive integral determinant of a
rational period match between two arithmetic non-CM parameters. -/
def DeterminantBound : Prop :=
  ∃ N : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ {x y : ℂ}, x ∉ twice → y ∉ twice →
    Cost x b → Cost y b → x ∉ exceptional → PeriodMatch x y →
      BoundedMatch ((Patch.pick x).value x) ((Patch.pick y).value y) (b^N)

/-- An upper bound for the required determinants within this tuple. -/
def SmallMatches (u : I → ℂ) (b : ℕ) : Prop :=
  ∀ i j, u i ∉ exceptional → PeriodMatch (u i) (u j) → BoundedMatch (periods u i) (periods u j) b

/-- Among the non-CM entries, distinct j-values have unrelated periods. -/
def Separate (u : I → ℂ) : Prop :=
  ∀ i j, u i ∉ exceptional → PeriodMatch (u i) (u j) → jInvariant (u i) = jInvariant (u j)

theorem SmallMatches.mono {u : I → ℂ} {b c : ℕ} (h : SmallMatches u b) (he : b ≤ c) :
    SmallMatches u c := fun i j hi hm => (h i j hi hm).mono he

theorem Separate.smallMatches {u : I → ℂ} (h : Separate u) (ha : ∀ i, u i ∉ twice) : SmallMatches u 1 := by
  intro i j hi hm
  have hp (k) := (Patch.pick _).positive_value (PlaneGraph.mem_pick (ha k))
  have he (k) := Delta.J_patch (Patch.pick _) (PlaneGraph.mem_pick (ha k))
  have hj : Delta.J (periods u j) = Delta.J (periods u i) :=
    add_right_cancel ((he j).trans ((h i j hi hm).symm.trans (he i).symm))
  obtain ⟨g,hg⟩ := (Delta.J_eq_iff (hp j) (hp i)).mp hj
  exact ⟨1,zero_lt_one,le_rfl,g,g.property,
    (div_eq_iff (row_ne (g.property.symm ▸ zero_lt_one) (hp i))).mp hg⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {u : X → I → ℂ}

theorem Costs.control (h : Costs M u) (ha : ∀ x i, u x i ∉ twice) (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, Chow.DefinedOverAlgebraics M.chow {x} →
      SmallMatches (u x) (pointBudget M x^k) → Control (periods (u x)) (pointBudget M x^N) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨C,_,hc⟩ := discriminant_arithmeticCost
  obtain ⟨d,hd⟩ := absorb_constant C (t*4)
  refine ⟨k+d+1,by omega,fun x hx hm => ?_⟩
  let b := pointBudget M x
  have hb := two_le_pointBudget M x
  refine ⟨fun i hi => ?_,fun i j hi hj => ?_⟩
  · have ha' : u x i ≠ 0 ∧ u x i ≠ 1 := by simpa [twice] using ha x i
    have he := mem_discIndex (show u x i ∈ exceptional from ⟨ha'.1,ha'.2,hi⟩)
    have hk : discIndex (u x i) ≤ b^d := hd hb (by
      simpa only [Nat.cast_pow,pow_mul] using hc (i:=0) (ht x hx i) he)
    exact ⟨_,hk.trans (Nat.pow_le_pow_right (by omega) (by omega)),primitivePoints_subset _ he.2⟩
  exact (hm i j (fun e => hi e.2.2) hj).mono (Nat.pow_le_pow_right (by omega) (by omega))

theorem DeterminantBound.smallMatches (h : DeterminantBound) (hc : Costs M u) (ha : ∀ x i, u x i ∉ twice) :
    ∃ k : ℕ, ∀ x, Chow.DefinedOverAlgebraics M.chow {x} → SmallMatches (u x) (pointBudget M x^k) := by
  obtain ⟨t,ht⟩ := hc
  obtain ⟨N,hN⟩ := h
  refine ⟨(t+1)*N,fun x hx i j hi hj => ?_⟩
  rw [pow_mul]
  have hb := two_le_pointBudget M x
  have hh : 2 ≤ pointBudget M x ^ (t+1) := hb.trans (Nat.le_self_pow (by omega) _)
  have he (k) := (ht x hx k).mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))
  exact hN hh (ha x i) (ha x j) (he i) (he j) hi hj

end
end ZilberPink.Legendre.IsogenyHeight
