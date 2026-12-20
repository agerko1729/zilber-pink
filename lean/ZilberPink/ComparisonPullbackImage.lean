import ZilberPink.ComparisonPullbackCost
import ZilberPink.ComparisonCostScalar
import ZilberPink.ComparisonLatticeReference
import ZilberPink.MTPullback

/-!
# Point budgets under regular maps of stable models

Both points must be arithmetic. The map itself need not be
defined over the algebraic numbers or be dominant.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set MvPolynomial Precision Legendre
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

theorem point_chartBounded (hf : M.RegularInCharts N f) (hM : M.StableOverAlgebraics) (hN : N.StableOverAlgebraics) :
    ∃ e : ℕ, ∀ (b : ℕ) (x : X), M.pointsOf (fun _ => x) 0 ∈ M.chartBounded b →
      Chow.DefinedOverAlgebraics N.chow {f x} → N.pointsOf (fun _ => f x) 0 ∈ N.chartBounded ((2+b)^e) := by
  classical
  letI := M.noetherian
  choose U i j P D ho hx he using hf
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  choose c hc using fun a : J × Fin m => arithmetic_ratio_cost (P a.1 a.2) (D a.1 a.2)
  obtain ⟨C,hC⟩ := Finite.exists_le c
  obtain ⟨d,hd⟩ := hM.point_cost_of_chartBounded
  obtain ⟨_,ht⟩ := hN.point_cost_of_chartCost
  let k := C+(d+1)
  refine ⟨3+k*m,fun b x hx' hz => ?_⟩
  obtain ⟨y,hy,hu⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
  obtain ⟨hi,hj,he⟩ := he y x hu
  have hm : 0 < m := N.coordinates_pos (f x)
  let B := 2+b
  have hb : 2 ≤ B := by unfold B; omega
  have hs (l : Fin m) : Locus.ArithmeticCost (fun _ : Fin 1 => N.chart (j y) (f x) l) (B^k) (B^k) := by
    let a : J × Fin m := (⟨y,hy⟩,l)
    have hh := hc a (hd b x hx' _ hi) (he l).1 ((ht _ hz _ hj).algebraic l) (he l).2
    have h' : c a ≤ B^C := ((hC a).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hb _)
    have h'' : c a * (1+B^d) ≤ B^k := by
      unfold k
      rw [pow_add]
      exact Nat.mul_le_mul h' (CM.absorb_one hb le_rfl)
    exact hh.mono ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans h'') h''
  have h := Locus.ArithmeticCost.of_coordinates hm hs
  rw [← pow_mul] at h
  have h₁ : B^k ≤ B^(k*m) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right k hm)
  have h₂ : 1 ≤ B^(k*m) := one_le_pow₀ (by omega)
  have hc := (show B^(k*m)+B^k+1 ≤ 3*B^(k*m) by omega).trans (IntegralImages.mul_pow_le hb 3 (k*m))
  exact N.chartBounded_mono hc (N.point_chartBounded_of_cost hj h)

end
end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
