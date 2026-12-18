import ZilberPink.CountableOptima
import ZilberPink.CurveCriterion
import ZilberPink.ImageCurves
import ZilberPink.ProjectiveConnected

/-!
# Smooth curves

Classical connectedness follows from algebraic irreducibility.
In arbitrary rank the locus conclusions on a smooth curve reduce
to finiteness of the points where orbit dimension drops by at
least two. On compact curves there is also an equivalent uniform
bound on integral detectors. In rank at most three the locus
conclusions hold for every closed input.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem imageConclusion_curve_low_rank_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hr : r ≤ 3) (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  V.imageConclusion_low_rank_curve hs hd M.classicallyConnected hr z hA

theorem conclusion_curve_low_rank_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hr : r ≤ 3) {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A :=
  conclusion_low_rank_curve V hr hs hd (Or.inr (hs.2.analyticCover M.classicallyConnected)) A hA

theorem imageNumerical_curve_iff_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (z : X) {Z : Subvariety X} :
    Z ∈ V.imageNumerical z ↔ ∃ x : X, (Z : Set X) = {x} ∧
      V.pointOrbitRank x + 2 ≤ V.data.a (whole X) :=
  V.imageNumerical_curve_iff hd (hs.2.analyticCover M.classicallyConnected) z

theorem imageConclusion_curve_iff_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A ↔ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}.Finite :=
  V.imageConclusion_curve_iff hd (hs.2.analyticCover M.classicallyConnected) z hA

theorem conclusion_curve_iff_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    {A : Set X} (hA : IsClosed A) :
    LocusConclusion V.data A ↔ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}.Finite :=
  V.conclusion_curve_iff hd (hs.2.analyticCover M.classicallyConnected) hA

theorem countable_special_curve_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1) :
    V.data.special.Countable := by
  by_cases h : sdim (whole X) = 1
  · exact V.countable_special_curve hs h (hs.2.analyticCover M.classicallyConnected)
  apply (countable_singleton (whole X)).mono
  intro Z _
  rw [mem_singleton_iff]
  by_contra hn
  have := sdim_strictMono hs.1 (lt_of_le_of_ne (le_whole Z) hn)
  have : 0 ≤ sdim Z := Int.natCast_nonneg _
  omega

theorem countable_optima_curve_smooth (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    {A : Set X} (hA : IsClosed A) : (optima V.data.e (inside A)).Countable :=
  V.countable_optima_of_countable_special hs
    (M.analyticCover_of_dim_le_one hs hd (hs.2.analyticCover M.classicallyConnected))
    (V.countable_special_curve_smooth hs hd) hA

theorem closedTransported_of_smooth_compact_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hk : M.ClassicallyCompact) : V.ClosedTransported := by
  have hd' : (Order.height (whole X)).toNat = 1 := by
    unfold sdim at hd
    omega
  exact V.closedTransported_of_compact_curve (hd' ▸ hs.2)
    (hs.2.analyticCover M.classicallyConnected) hk

theorem closedTransported_of_smooth_projective_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hp : M.Projective) : V.ClosedTransported :=
  V.closedTransported_of_smooth_compact_curve hs hd hp.classicallyCompact

theorem conclusion_iff_of_smooth_compact_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hk : M.ClassicallyCompact) (A : Set X) : LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_of_compact_curve hs hd (hs.2.analyticCover M.classicallyConnected) hk A

theorem imageConclusion_iff_of_smooth_compact_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hk : M.ClassicallyCompact) (z : X) (A : Set X) : V.ImageLocusConclusion z A ↔ V.BoundedMaxima A :=
  (V.imageLocusConclusion_iff
    (M.analyticCover_of_dim_le_one hs hd.le (hs.2.analyticCover M.classicallyConnected)) z A).trans
    (V.conclusion_iff_of_smooth_compact_curve hs hd hk A)

theorem conclusion_iff_of_smooth_projective_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hp : M.Projective) (A : Set X) : LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_of_smooth_compact_curve hs hd hp.classicallyCompact A

theorem imageConclusion_iff_of_smooth_projective_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hp : M.Projective) (z : X) (A : Set X) : V.ImageLocusConclusion z A ↔ V.BoundedMaxima A :=
  V.imageConclusion_iff_of_smooth_compact_curve hs hd hp.classicallyCompact z A

end ZilberPink.Coordinates.Variation
