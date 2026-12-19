import ZilberPink.CMHeightPower

/-!
# Cost of each elliptic parameter in an arithmetic presentation

Normalized coordinates and arithmetic scalar equations give
polynomial bounds. Projection to a slot preserves such bounds.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Precision Factors
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {I : Type}
    {u : X → I → ℂ}

def Cost (x : ℂ) (b : ℕ) : Prop := Locus.ArithmeticCost (fun _ : Fin 1 => x) b b

theorem Cost.mono {x : ℂ} {b c : ℕ} (h : Cost x b) (hc : b ≤ c) : Cost x c :=
  Locus.ArithmeticCost.mono h hc hc

def Costs (M : ProjectiveModel X n) (u : X → I → ℂ) : Prop :=
  ∃ N : ℕ, ∀ x, Chow.DefinedOverAlgebraics M.chow {x} → ∀ i, Cost (u x i) (pointBudget M x ^ N)

theorem Costs.power (D B : ModelObj) {v : B.X → I → ℂ} (h : Costs B.M v)
    (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (k : ℕ) :
    Costs (D.power B k).M (external D B v k) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨N,hN⟩ := D.slot_pointBudget B hD hB k
  refine ⟨N*t,fun x hx i => ?_⟩
  rw [pow_mul]
  obtain ⟨hy,hb⟩ := hN x hx i.1
  exact (ht _ hy i.2).mono (Nat.pow_le_pow_left hb t)

variable [IrreducibleSpace X]

theorem costs_of_coordinates (hM : M.StableOverAlgebraics)
    (hf : ∀ x i, ∃ j k, M.rep x j ≠ 0 ∧ u x i = M.chart j x k) : Costs M u := by
  obtain ⟨N,hN⟩ := hM.point_cost_of_chartCost
  refine ⟨N,fun x hx i => ?_⟩
  obtain ⟨j,k,hj,he⟩ := hf x i
  rw [he]
  exact (hN x hx j hj).restrict (fun _ : Fin 1 => k)

theorem costs_of_equations [Finite I] (hM : M.StableOverAlgebraics)
    (hf : ∀ i, M.ScalarEquations (fun x => u x i) (algebraMap (algebraicClosure ℚ ℂ) ℂ)) : Costs M u := by
  choose c hc using fun p : I × Fin n => (hf p.1).value_cost p.2
  obtain ⟨K,hK⟩ := Finite.exists_le c
  obtain ⟨D,hD⟩ := hM.point_cost_of_chartCost
  refine ⟨K+(D+1),fun x hx i => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  let b := pointBudget M x
  have hb := two_le_pointBudget M x
  have hk : c (i,j) ≤ b^K := ((hK (i,j)).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hb _)
  have ht : c (i,j)*(1+b^D) ≤ b^(K+(D+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hk (absorb_one hb le_rfl)
  exact (hc (i,j) hj (hD x hx j hj)).mono ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans ht) ht

theorem costs_of_graphs [Finite I] (hM : M.StableOverAlgebraics)
    (hf : ∀ i, Chow.DefinedOverAlgebraics (M.segre (AffineLine.model ∅)).chow (M.scalarGraph (fun x => u x i))) :
    Costs M u :=
  costs_of_equations hM (fun i => ProjectiveModel.scalarEquations_of_definedOverAlgebraics (hf i))

theorem costs_standard : Costs line.M (values axis) := by
  apply costs_of_coordinates stable_line
  intro x i
  exact ⟨0,1,by simp [line],by simp [values,axis,line]⟩

open PeriodSquare in
theorem costs_square : Costs PeriodSquare.plane.M PeriodSquare.coords := by
  apply costs_of_coordinates stable_plane
  intro x i
  have hj : PeriodSquare.M.rep x (Segre.index 0 0) ≠ 0 :=
    (L.segre_nonzero_iff L).mpr ⟨by simp [L],by simp [L]⟩
  fin_cases i
  · exact ⟨Segre.index 0 0,Segre.index 1 0,hj,(show A.f x = L.chart 0 x.fst 1 by simp [A,parameter,L]).trans
      (congrFun (L.segre_chart_col L (i:=0) (j:=0) (u:=x) (by simp [L])).symm 1)⟩
  exact ⟨Segre.index 0 0,Segre.index 0 1,hj,(show B.f x = L.chart 0 x.snd 1 by simp [B,parameter,L]).trans
      (congrFun (L.segre_chart_row L (i:=0) (j:=0) (u:=x) (by simp [L])).symm 1)⟩

end
end ZilberPink.Legendre.IsogenyHeight
