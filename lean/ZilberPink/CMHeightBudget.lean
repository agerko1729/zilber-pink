import ZilberPink.CMHeightChart
import ZilberPink.CMHeightScalar

/-!
# Discriminants on arithmetic Legendre parameter graphs

Either a normalized coordinate or an arithmetic scalar graph
suffices to relate a CM parameter to the cost of the point.
-/

namespace ZilberPink.Legendre

open Coordinates Precision
noncomputable section

theorem CM.absorb_constant (C : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ {b m : ℕ}, 2 ≤ b → (m:ℝ) ≤ C*(b:ℝ)^k → m ≤ b^N := by
  obtain ⟨t,ht⟩ := exists_nat_gt C
  refine ⟨t+k,fun {b m} hb hm => ?_⟩
  have h : t ≤ b^t := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb t)
  have hc : C ≤ (b:ℝ)^t := ht.le.trans (by exact_mod_cast h)
  have he : (m:ℝ) ≤ (b:ℝ)^(t+k) := by
    rw [pow_add]
    exact hm.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  exact_mod_cast he

theorem CM.absorb_one {b k m : ℕ} (hb : 2 ≤ b) (hm : m ≤ b^k) : 1+m ≤ b^(k+1) := by
  have ht : 1 ≤ b^k := one_le_pow₀ (by omega)
  rw [pow_succ]
  exact (show 1+m ≤ b^k * 2 by omega).trans (Nat.mul_le_mul_left _ hb)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

def pointBudget (M : ProjectiveModel X n) (x : X) : ℕ := 2+M.chartCost (M.pointsOf (fun _ => x) 0)

omit [IrreducibleSpace X] in
theorem two_le_pointBudget (M : ProjectiveModel X n) (x : X) : 2 ≤ pointBudget M x :=
  Nat.le_add_right _ _

def Parameter.HasDiscriminantBound (A : Parameter M) : Prop :=
  ∃ N : ℕ, ∀ x, Chow.DefinedOverAlgebraics M.chow {x} → ∀ m, A.f x ∈ parameterPoints m →
    m ≤ pointBudget M x ^ N

theorem Parameter.discriminantBound_of_coordinates (A : Parameter M) (hM : M.StableOverAlgebraics)
    (hf : ∀ x, ∃ j i, M.rep x j ≠ 0 ∧ A.f x = M.chart j x i) : A.HasDiscriminantBound := by
  obtain ⟨C,k,_,h⟩ := discriminant_chartCost hM
  obtain ⟨N,hN⟩ := CM.absorb_constant C k
  refine ⟨N,fun x hx m hm => hN (two_le_pointBudget M x) ?_⟩
  obtain ⟨j,i,hj,he⟩ := hf x
  simpa only [pointBudget,Nat.cast_add,Nat.cast_ofNat] using h hx hj (he ▸ hm)

theorem Parameter.discriminantBound_of_equations (A : Parameter M) (hM : M.StableOverAlgebraics)
    (hf : M.ScalarEquations A.f (algebraMap (algebraicClosure ℚ ℂ) ℂ)) : A.HasDiscriminantBound := by
  choose c hc using hf.value_cost
  obtain ⟨K,hK⟩ := Finite.exists_le c
  obtain ⟨D,hD⟩ := hM.point_cost_of_chartCost
  obtain ⟨C,_,h⟩ := discriminant_arithmeticCost
  obtain ⟨N,hN⟩ := CM.absorb_constant C ((K+(D+1))*4)
  refine ⟨N,fun x hx m hm => hN (two_le_pointBudget M x) ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  let b := pointBudget M x
  have hb := two_le_pointBudget M x
  have hk : c j ≤ b^K := ((hK j).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hb _)
  have ht : c j*(1+b^D) ≤ b^(K+(D+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hk (CM.absorb_one hb le_rfl)
  have hv := (hc j hj (hD x hx j hj)).mono ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans ht) ht
  simpa only [Nat.cast_pow,pow_mul] using h (i := 0) hv hm

theorem Parameter.discriminantBound_of_graph (A : Parameter M) (hM : M.StableOverAlgebraics)
    (hf : Chow.DefinedOverAlgebraics (M.segre (AffineLine.model ∅)).chow (M.scalarGraph A.f)) :
    A.HasDiscriminantBound :=
  A.discriminantBound_of_equations hM (ProjectiveModel.scalarEquations_of_definedOverAlgebraics hf)

end
end ZilberPink.Legendre
