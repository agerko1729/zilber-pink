import ZilberPink.GeometryDimensions
import ZilberPink.ImageConclusion
import ZilberPink.PeriodDimension

/-!
# Numerical exceptions on curves in arbitrary rank

On a base of dimension at most one with a connected analytic
cover, a numerical exception is precisely a point at which the
orbit dimension drops by at least two. The criterion also covers
zero period dimension, when there is no drop. For each closed
input, finiteness of this point set is equivalent to both locus
conclusions together.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}

theorem domain_point [T1Space X] (x : X) : V.data.a (point x) = V.pointOrbitRank x := by
  obtain ⟨y, hy, he⟩ := (V.domain_isGreatest (point x)).1
  exact he.symm.trans (congrArg V.pointOrbitRank (mem_singleton_iff.mp hy))

theorem period_point [T1Space X] (x : X) : V.data.p (point x) = 0 := by
  change (maxRank r (V.periodTest {x}) : ℤ) = 0
  rw [period_zero_at_point, Nat.cast_zero]

variable (hd : sdim (whole X) ≤ 1) (hc : AnalyticCover M univ)

include hd hc in
theorem point_numerical_iff_curve [T1Space X] (x : X) :
    point x ∈ V.data.numerical ↔ V.pointOrbitRank x + 2 ≤ V.data.a (whole X) := by
  have ha := V.domain_point x
  have hp := V.period_point x
  have hp' := (V.period_le_sdim (whole X)).trans hd
  constructor
  · rintro ⟨hs, hδ⟩
    change V.data.δ (point x) < V.data.δ (whole X) at hδ
    have hn : point x ≠ whole X := fun e => lt_irrefl _ (e ▸ hδ)
    have hpos := V.period_pos_of_special (Y := whole X) hc hs (lt_of_le_of_ne (le_whole _) hn)
    unfold Data.δ at hδ
    omega
  · intro h
    refine ⟨?_, ?_⟩
    · intro Y hY he
      have hwhole : Y = whole X := by
        by_contra hn
        have hdim := (sdim_strictMono (M.height_lt_top (whole X))) hY
        have hdim' := (sdim_strictMono (M.height_lt_top (whole X))) (lt_of_le_of_ne (le_whole Y) hn)
        have h₀ : 0 ≤ sdim (point x) := Int.natCast_nonneg _
        omega
      subst Y
      have heq := V.domain_eq_of_analyticCover (Y := whole X) hc (le_whole (point x)) he.symm
      omega
    · change V.data.a (point x) - V.data.p (point x) < V.data.a (whole X) - V.data.p (whole X)
      omega

include hd hc in
theorem numerical_curve_iff :
    Z ∈ V.data.numerical ↔ ∃ x : X, (Z : Set X) = {x} ∧
      V.pointOrbitRank x + 2 ≤ V.data.a (whole X) := by
  letI := M.t1
  constructor
  · intro h
    have hn : Z ≠ whole X := by rintro rfl; exact lt_irrefl _ h.2
    obtain ⟨x, rfl⟩ := eq_point_of_lt_curve (M.height_lt_top (whole X)) hd hn
    exact ⟨x, rfl, (V.point_numerical_iff_curve hd hc x).mp h⟩
  · rintro ⟨x, he, h⟩
    have heq : Z = point x := SetLike.coe_injective he
    exact heq.symm ▸ (V.point_numerical_iff_curve hd hc x).mpr h

include hd hc in
theorem locus_numerical_curve :
    locus V.data.numerical = {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)} := by
  letI := M.t1
  ext x
  constructor
  · intro hx
    obtain ⟨Z, hz, hxz⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, he, hy⟩ := (V.numerical_curve_iff hd hc).mp hz
    rw [he, mem_singleton_iff] at hxz
    exact hxz.symm ▸ hy
  · intro hx
    exact mem_iUnion₂.mpr ⟨point x, (V.point_numerical_iff_curve hd hc x).mpr hx, mem_singleton x⟩

include hd hc in
/-- The criterion is independent of which closed input is used. -/
theorem conclusion_curve_iff {A : Set X} (hA : IsClosed A) :
    LocusConclusion V.data A ↔ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}.Finite := by
  letI := M.t1
  letI := M.noetherian
  have hfin := M.height_lt_top (whole X)
  constructor
  · intro h
    rw [← V.locus_numerical_curve hd hc, h.1.2.1]
    apply h.1.1.biUnion
    intro Z hz
    obtain ⟨x, he, _⟩ := (V.numerical_curve_iff hd hc).mp hz.1
    rw [he]
    exact finite_singleton _
  · intro h
    have hn : V.data.numerical.Finite := by
      apply (h.image point).subset
      intro Z hz
      obtain ⟨x, he, hx⟩ := (V.numerical_curve_iff hd hc).mp hz
      exact ⟨x, hx, SetLike.coe_injective he.symm⟩
    refine ⟨finiteLocus_of_finite_max hfin _ (hn.subset fun _ h => h.1), ?_⟩
    by_cases he : A = univ
    · apply finiteLocus_of_whole_mem hfin
      right
      exact ⟨fun Y h => (not_lt_of_ge (le_whole Y) h).elim, he.symm ▸ subset_univ _⟩
    · apply finiteLocus_of_finite_max hfin
      exact (hn.union (finite_inside_curve hfin hd hA he)).subset (fun _ h => h.1.imp_right And.right)

include hd hc in
private theorem analyticCover_curve (Y : Subvariety X) : AnalyticCover M (Y : Set X) := by
  by_cases h : Y = whole X
  · subst Y
    exact hc
  letI := M.t1
  obtain ⟨x, rfl⟩ := eq_point_of_lt_curve (M.height_lt_top (whole X)) hd h
  exact M.analyticCover_singleton x

include hd hc in
theorem imageNumerical_curve_iff (z : X) :
    Z ∈ V.imageNumerical z ↔ ∃ x : X, (Z : Set X) = {x} ∧
      V.pointOrbitRank x + 2 ≤ V.data.a (whole X) := by
  rw [V.imageNumerical_eq (analyticCover_curve hd hc) z, V.numerical_curve_iff hd hc]

include hd hc in
theorem imageConclusion_curve_iff (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A ↔ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}.Finite :=
  (V.imageLocusConclusion_iff (analyticCover_curve hd hc) z A).trans (V.conclusion_curve_iff hd hc hA)

include hd hc in
/-- At ambient orbit dimension two, only rank-zero point orbits matter. -/
theorem imageConclusion_curve_iff_of_domain_two (ha : V.data.a (whole X) = 2)
    (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A ↔ {x | V.pointOrbitRank x = 0}.Finite := by
  have he : {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)} = {x | V.pointOrbitRank x = 0} := by
    ext x
    have h : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
    simp only [mem_setOf_eq, ha]
    omega
  rw [V.imageConclusion_curve_iff hd hc z hA, he]

end ZilberPink.Coordinates.Variation
