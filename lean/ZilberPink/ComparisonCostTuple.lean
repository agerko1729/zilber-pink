import ZilberPink.ComparisonCostElliptic
import ZilberPink.ComparisonCostMarking
import ZilberPink.CMHeightTuple
import ZilberPink.EllipticModularCM

/-!
# Height bounds for arbitrary integral elliptic systems

There is no field-of-definition condition on the Hodge filtrations.
The bound for sums applies on the simultaneous CM locus.
-/

namespace ZilberPink.Coordinates.Variation.IsElliptic

open Set Legendre
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {V : Variation M 2}

theorem gradeBound (h : V.IsElliptic) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    CM.HasGradeBound V {x | V.pointOrbitRank x = 0} := by
  obtain ⟨Q,U,hh,hq⟩ := CM.exists_elliptic_marked_cost h hs
  obtain ⟨k,hk⟩ := discriminant_of_upperCharts U hs hM
  refine ⟨Q,1+k*2,fun x hx he => ?_⟩
  obtain ⟨m,_,hm⟩ := CM.exists_primitivePoints (U.pos x x (U.covers x)) ((hh x).mp hx)
  apply (hq x m (CM.primitivePoints_subset m hm)).mono
  rw [pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul (two_le_pointBudget M x) (Nat.pow_le_pow_left (hk x he hm rfl) _)

theorem point_height (h : V.IsElliptic) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    V.ArithmeticPointHeightBound univ := by
  obtain ⟨N,hN⟩ := (h.gradeBound hs hM).point_height
  let g := V.intrinsicHeight (whole X)
  refine ⟨max N g,fun x _ hx => ?_⟩
  let Z := M.pointsOf (fun _ => x) 0
  let b := pointBudget M x
  have hb : 2 ≤ b := two_le_pointBudget M x
  have hp : 0 < b := by omega
  change V.intrinsicHeight Z ≤ b^max N g
  by_cases he : V.pointOrbitRank x = 0
  · exact (hN x he hx).trans (Nat.pow_le_pow_right hp (le_max_left N g))
  have h₀ : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  have h₁ := (V.domain_isGreatest Z).2 ⟨x,mem_singleton _,rfl⟩
  have h₂ := V.domain_le_one_low_rank (by decide) (whole X)
  have hl : Z ≤ whole X := fun _ _ => mem_univ _
  have h₃ := V.domain_mono hl
  have hh : V.intrinsicHeight Z = g := V.intrinsicHeight_eq_of_group hs hl
    (V.group_eq_of_domain_eq_smooth hs hl (by omega))
  rw [hh]
  exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)).trans
    (Nat.pow_le_pow_right hp (le_max_right N g))

end
end ZilberPink.Coordinates.Variation.IsElliptic

namespace ZilberPink.Legendre.Factors

open Coordinates
noncomputable section

variable {S : ModelObj} {k : ℕ} {V : Fin k → Variation S.M 2} (h : ∀ i, (V i).IsElliptic)

theorem ellipticSum_gradeBound (hM : S.M.StableOverAlgebraics) :
    CM.HasGradeBound (ellipticSum h).V {x | (ellipticSum h).V.pointOrbitRank x = 0} := by
  apply CM.hasGradeBound_sum
  intro U hU
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
  exact ((h i).gradeBound S.smooth hM).mono (fun x hx => (ellipticSum_point_zero h x).mp hx i)

end
end ZilberPink.Legendre.Factors
