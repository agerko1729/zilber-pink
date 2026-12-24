import ZilberPink.HodgeHeight.Uniform
import ZilberPink.BKUFrozenFinite
import ZilberPink.FrozenPowerPeriod
import ZilberPink.SpinFullCurve
import ZilberPink.ZFOptimum

/-!
# Failure of uniformity with arbitrary fixed factors

Adjoin different constant fibers to a single moving variation.
Even with the same marked point group, uncountably many distinct
point divisors occur. Each selected variation has finite optima.
-/

namespace ZilberPink.Legendre.Reciprocal

open Coordinates AffineLine Set
noncomputable section

/-- A common marked group prescribes both the full integral order
and its discriminant at the singleton. -/
def frozenDivisors (V : Variation base.M 6) (G : Set (Mat 12)) : Set (Subvariety Line) :=
  {Y | ∃ x : Line, Y = point x ∧
    let W := V.frozenPair x
    W.weight = 0 ∧ W.FiniteOptima ∧ W.data.p (whole Line) = 1 ∧
    W.data.a (whole Line) = 4 ∧ W.pointOrbitRank x = 2 ∧ W.markedGroup x x = G ∧
    Y ∈ W.data.special ∧ Y ∈ optima W.data.e univ ∧ Y ∈ Slicing.lossTwo (B:=base) W ∧
    Y ∈ W.boundedDiscriminant (B:=base) (HodgeCommutant.discriminant G)}

private theorem not_countable_line : ¬ (univ : Set Line).Countable := by
  intro h
  have hc : (univ : Set ℂ).Countable := (poles.countable_toSet.union (h.image coord)).mono (by
    intro x _
    by_cases hx : x ∈ poles
    · exact Or.inl hx
    exact Or.inr ⟨AffineLine.of x hx, mem_univ _, rfl⟩)
  exact Set.not_countable_univ (α:=ℝ) (hc.preimage Complex.ofReal_injective)

theorem uncountable_frozenDivisors :
    ∃ (V : Variation base.M 6) (z : Line) (G : Set (Mat 12)),
      V.weight = 0 ∧ V.FullMonodromyLie base.smooth z ∧
      V.data.p (whole Line) = 1 ∧ V.data.a (whole Line) = 2 ∧ RationalGroup G ∧
      ¬ (frozenDivisors V G).Countable := by
  classical
  let z := Classical.arbitrary Line
  obtain ⟨D⟩ := system.exists_monodromySplit_smooth base.smooth z
  obtain ⟨hs, hp, ha, hF⟩ := moving_ranks D
  obtain ⟨V, hw, hf, hp', ha', hv⟩ : ∃ V : Variation base.M 6, V.weight = 0 ∧ V.FullMonodromyLie base.smooth z ∧
      V.data.p (whole Line) = 1 ∧ V.data.a (whole Line) = 2 ∧
      ∀ x : Line, ¬ IsAlgebraic ℚ (coord x) → (V.frozenPair x).FiniteOptima := by
    rw [←hs]
    exact ⟨D.moving.variation, D.moving.weighted.weight, hF, hp, ha, finiteOptima_frozen_moving D⟩
  have hd : sdim (whole Line) = 1 := sdim_whole poles
  let F := {G : Set (Mat 12) | RationalGroup G}
  have hc : ∃ G ∈ F, ¬ (frozenDivisors V G).Countable := by
    by_contra! h
    have hi : Function.Injective (point : Line → Subvariety Line) := by
      intro x y he
      exact (show x ∈ (point y : Set Line) from he ▸ (show x ∈ (point x : Set Line) from rfl))
    have h₁ := (Algebraic.countable ℚ ℂ).preimage (coord_injective (F:=poles))
    have h₂ := (V.countable_special_smooth base.smooth (V.closedTransported base.smooth)).preimage hi
    have h₃ := ((countable_rationalGroups 12).biUnion h).preimage hi
    refine not_countable_line ((h₁.union (h₂.union h₃)).mono ?_)
    intro x _
    by_cases hx : IsAlgebraic ℚ (coord x)
    · exact Or.inl hx
    by_cases hr : V.pointOrbitRank x < V.data.a (whole Line)
    · exact Or.inr (Or.inl ((V.special_point_iff_orbit_drop_curve base.smooth hd.le hp'.ge x).mpr hr))
    have hu := (V.domain_isGreatest (whole Line)).2 ⟨x, mem_univ _, rfl⟩
    have hy : V.pointOrbitRank x = 2 := by omega
    let W := V.frozenPair x
    have h0 : W.data.a (whole Line) = 4 := by rw [V.frozenPair_orbit x hf, hy, ha']; decide
    have h1 : W.pointOrbitRank x = 2 := (V.frozenPair_point x).trans hy
    have h2 := hf.frozen_numerical_curve hd.le ha'.ge x
    have h3 := congrFun (ShortPower.period_frozenPair (A:=base) V.asWeighted x) (whole Line)
    refine Or.inr (Or.inr (mem_iUnion₂.mpr ⟨W.markedGroup x x, W.markedGroup_rational (W.covers x), ?_⟩))
    refine ⟨x, rfl, hw, hv x hx, h3.trans hp', h0, h1, rfl, h2.1, ?_, ?_, ?_⟩
    · rw [W.optima_curve_eq_insert_numerical base.smooth hd.le]
      exact mem_insert_of_mem _ h2
    · change sdim (point x) + 1 = sdim (whole Line) ∧ W.data.a (point x) + 2 ≤ W.data.a (whole Line)
      rw [base.point_dim, hd, W.domain_point, h1, h0]
      decide
    obtain ⟨y, hy', hg⟩ := (W.group_isGreatest (point x)).1
    change y = x at hy'
    subst y
    exact ⟨x, rfl, hg, le_rfl⟩
  obtain ⟨G, hG, h⟩ := hc
  exact ⟨V, z, G, hw, hf, hp', ha', hG, h⟩

end
end ZilberPink.Legendre.Reciprocal
