import ZilberPink.AndreOort.Theorem
import ZilberPink.CompactCounts.Invariants
import ZilberPink.MOSmall

/-!
# Members of orbit rank zero

Finiteness of optimal CM points on Legendre powers transfers to
any complex variation with a modular presentation of its orbit ranks.
Finite sums of elliptic variations have such a presentation by
`ellipticSum_presentation`. The charts may include constant periods.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates TriangleCusp DisjointCusp Factors
noncomputable section

variable {B : ModelObj} {r k : ℕ}

private theorem inside_zero {V : Variation B.M r} {W : Subvariety B.X} (h : V.data.a W = 0) :
    W ∈ inside {x | V.pointOrbitRank x = 0} := by
  intro x hx
  exact le_antisymm (((V.domain_isGreatest W).2 ⟨x,hx,rfl⟩).trans_eq h) (Filtered.rank_nonneg _ _)

variable (V : Variation B.M r) (hr : ∃ U : Fin k → UpperCharts B.M,
  ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
include hr

theorem finite_optimal_points_zero {A : Set B.X} (hA : IsClosed A) :
    {x | point x ∈ optima V.data.e (inside A) ∧ V.pointOrbitRank x = 0}.Finite := by
  obtain ⟨U,hU⟩ := hr
  refine ConjugateCount.finite_optimal_invariants V U hU (fun _ a => a = 0) ?_ hA
  exact fun Y => (finite_optimal_cm k Y).subset fun x hx =>
    ⟨hx.2,((ordinary_decomposition k).point_zero_iff x).mp hx.1⟩

/-- The input may be reducible and the members may have positive dimension. -/
theorem finite_optima_zero {A : Set B.X} (hA : IsClosed A) :
    {W ∈ optima V.data.e (inside A) | V.data.a W = 0}.Finite := by
  letI := B.M.noetherian
  have hf (Y : Subvariety B.X) := RankSections.finite_optima_in (V := V)
    (R := {x | V.pointOrbitRank x = 0}) (fun T => finite_optimal_points_zero V hr T.isClosed) Y
  refine ((finite_maximalMembers_inside hA).biUnion fun Y _ => hf Y).subset ?_
  rintro W ⟨hw,ha⟩
  obtain ⟨Y,hY,hWY⟩ := exists_maximal_inside hA hw.1
  exact mem_iUnion₂.mpr ⟨Y,hY,optimal_restrict hw hWY hY.1,inside_zero ha⟩

theorem finite_maximal_atypical_zero {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    {W ∈ maximalMembers (BKU.atypical V hg) | V.data.a W = 0}.Finite := by
  have hf := RankSections.finite_atypical_in (R := {x | V.pointOrbitRank x = 0}) hg hl hp
    (fun T => finite_optimal_points_zero V hr T.isClosed)
  exact hf.subset fun _ hw => ⟨hw.1,inside_zero hw.2⟩

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Orbit rank zero on the moving part

On such a member the fixed summand accounts for the entire orbit
rank. On every larger member it contributes at most that same rank
in addition to the moving rank. No independence of the two summands
is required.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates TriangleCusp Factors
noncomputable section

variable {B : ModelObj} {r k : ℕ} {V : Variation B.M r} {z : B.X}

/-- A member of moving rank zero which is optimal for the original
variation is optimal for the moving variation on the same input. -/
theorem optimal_moving_of_zero (D : V.MonodromySplit B.smooth z)
    {A : Set B.X} {W : Subvariety B.X} (ho : W ∈ optima V.data.e (inside A))
    (hz : D.moving.variation.data.a W = 0) :
    W ∈ optima D.moving.variation.data.e (inside A) := by
  let M := D.moving.variation
  let C := D.fixed.variation
  have hf (Y : Subvariety B.X) : C.data.a Y = C.data.a (whole B.X) :=
    C.domain_eq_smooth B.smooth (le_whole Y) (C.group_eq_of_period_zero_smooth B.smooth D.zero (le_whole Y))
  refine ⟨ho.1,fun Y hY hlt => ?_⟩
  have h := ho.2 Y hY hlt
  rw [← D.defect] at h
  change (M.directSum C rfl).data.a W - sdim W < (M.directSum C rfl).data.a Y - sdim Y at h
  have hlo := (M.directSum_quotient_right C rfl).orbit_le W
  have hhi := M.directSum_domain_le C rfl Y
  rw [hf W] at hlo
  rw [hf Y] at hhi
  change M.data.a W - sdim W < M.data.a Y - sdim Y
  change M.data.a W = 0 at hz
  omega

variable (D : V.MonodromySplit B.smooth z) (hr : ∃ U : Fin k → UpperCharts B.M,
  ∀ x, D.moving.variation.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
include hr

theorem finite_optima_moving_zero {A : Set B.X} (hA : IsClosed A) :
    {W ∈ optima V.data.e (inside A) | D.moving.variation.data.a W = 0}.Finite :=
  (finite_optima_zero _ hr hA).subset fun _ hw => ⟨optimal_moving_of_zero D hw.1 hw.2,hw.2⟩

theorem finite_optimal_points_moving_zero {A : Set B.X} (hA : IsClosed A) :
    {x | point x ∈ optima V.data.e (inside A) ∧ D.moving.variation.pointOrbitRank x = 0}.Finite := by
  refine (finite_optimal_points_zero _ hr hA).subset fun x hx => ⟨?_,hx.2⟩
  exact optimal_moving_of_zero D hx.1 ((D.moving.variation.domain_point x).trans hx.2)

theorem finite_maximal_atypical_moving_zero {a : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup a ≤ Γ) (hl : V.DomainLevel B.smooth a Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    {W ∈ maximalMembers (BKU.atypical V hg) | D.moving.variation.data.a W = 0}.Finite := by
  have hf := RankSections.finite_atypical_in (R := {x | D.moving.variation.pointOrbitRank x = 0}) hg hl hp
    (fun T => finite_optimal_points_moving_zero D hr T.isClosed)
  refine hf.subset fun W hw => ⟨hw.1,fun x hx => ?_⟩
  exact le_antisymm (((D.moving.variation.domain_isGreatest W).2 ⟨x,hx,rfl⟩).trans_eq hw.2)
    (Filtered.rank_nonneg _ _)

end
end ZilberPink.Legendre.HeckeExcess
