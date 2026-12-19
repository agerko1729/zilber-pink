import ZilberPink.AAKList
import ZilberPink.AAKBasis
import ZilberPink.AAKNeighborhood

/-!
# Finite tests on normalized tangent directions
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Sampling Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n m k d : ℕ} (M : ProjectiveModel X n)
    {Z : Subvariety X} {K : Set M.Points} {x : X} {j : Fin n} {F : X → Vec m} {s : ℝ}
    {P : Matrix (Fin n) (Fin m) ℂ}

/-- The derivative bound is independent of the parametrization of the subvariety. -/
theorem exists_test_basis (hK : IsCompact K) (hx : M.point x ∈ K) (hz : x ∈ (Z : Set X))
    (hj : ∀ u ∈ K, M.rep (M.value u) j ≠ 0) (hF : ∀ u ∈ K, M.GermAnalytic F (M.value u))
    (hp : ∀ u ∈ K, P.mulVec (F (M.value u)) = M.chart j (M.value u))
    (hs : 0 < s) (hk : 3 ≤ k) (hm : m ≤ k) (hR : ∀ u ∈ K, ‖F (M.value u)‖ ≤ k)
    (hgap : ∀ u ∈ K, sqLength (M.chart j (M.value u) - M.chart j x) < s^2 → u ∈ interior K)
    (hd : (Order.height Z).toNat = d) :
    ∃ (a : Fin d → Fin n) (y : X) (W : Matrix (Fin m) (Fin d) ℂ),
      y ∈ (Z : Set X) ∧ M.point y ∈ K ∧ ‖M.chart j y - M.chart j x‖ ≤ s ∧
      (∃ B : M.ImmersedPlot Z y d, B.GraphBasis j F P a W) ∧
      ∀ p ∈ tests (Fin m) k, ∀ i,
        ‖polyDiff p (F y) (W.col i)‖^2 ≤ 4 * ‖eval (F y) p‖ * (n / penalty m k s) := by
  subst d
  obtain ⟨y,hy,hyK,hclose,B,hv⟩ := M.exists_test_sample hK hx hz hj hF hs hk hm hR hgap
  have ht : M.Near y (fun x => P.mulVec (F x) = M.chart j x) := by
    apply (M.eventually_point_iff y (fun u => P.mulVec (F (M.value u)) = M.chart j (M.value u))).mp
    filter_upwards [mem_interior_iff_mem_nhds.mp hyK] with u hu
    exact hp u hu
  obtain ⟨a,W,hB⟩ := B.exists_graphBasis (hj _ (interior_subset hyK)) (hF _ (interior_subset hyK)) ht
  refine ⟨a,y,W,hy,interior_subset hyK,norm_le_of_sqLength_le hs.le hclose.le,⟨B,hB⟩,fun p h i => ?_⟩
  obtain ⟨v,he,he'⟩ := hB.lifts i
  have hb : sqLength ((P*W).col i) ≤ n := sqLength_le_of_bounded (fun k => hB.bound k i)
  have hh := hv p h v
  rw [← he,← he'] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (penalty_pos m k hs).le) (by positivity))

end
end ZilberPink.Coordinates.ProjectiveModel
