import ZilberPink.ComparisonCostSample
import ZilberPink.CMHeightOptimal
import ZilberPink.SaturatedConclusion

/-!
# Transferring point height estimates to flat arithmetic subvarieties

All points of a subvariety of period rank zero realize its generic
group dimension. The arithmetic sample may be a singular point.
-/

namespace ZilberPink.Coordinates.Variation

open Set Legendre
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {S A : Set X}

theorem ArithmeticPointHeightBound.flat_height (h : V.ArithmeticPointHeightBound S)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ Z ∈ M.arithmeticInside S, V.data.p Z = 0 →
      V.intrinsicHeight Z ≤ (2+M.chartCost Z)^N := by
  obtain ⟨d,hd⟩ := hM.exists_small_point
  obtain ⟨k,hk⟩ := h
  refine ⟨d*k,fun Z hZ hp => ?_⟩
  obtain ⟨x,hx,ha,hb⟩ := hd Z hZ.2
  have hl : M.pointsOf (fun _ => x) 0 ≤ Z := singleton_subset_iff.mpr hx
  rw [← V.intrinsicHeight_eq_of_group hs hl (V.group_eq_of_period_zero_smooth hs hp hl),pow_mul]
  exact (hk x (hZ.1 hx) ha).trans (Nat.pow_le_pow_left hb _)

theorem ArithmeticPointHeightBound.optimal_of_period_le_one (h : V.ArithmeticPointHeightBound A)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : IsClosed A)
    (hp : V.data.p (whole X) ≤ 1) : V.OptimalHeightBound A := by
  obtain ⟨N,hN⟩ := h.flat_height hs hM
  apply V.optimalHeightBound_of_proper hM hA
  refine ⟨N,fun Z hz Y hy hlt => hN Z hz.1 ?_⟩
  have hd := sdim_strictMono hs.1 hlt
  have he := hz.2 Y hy hlt
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at he
  have hm := V.domain_mono (le_whole Y)
  have hl := V.period_mono (le_whole Z)
  have hn : 0 ≤ V.data.p Z := Int.natCast_nonneg _
  by_contra hu
  have hh := V.domain_eq_smooth hs (le_whole Z) (V.group_eq_of_full_period hs (show
    V.data.p Z = V.data.p (whole X) by omega))
  omega

theorem ArithmeticPointHeightBound.zero_height (h : V.ArithmeticPointHeightBound {x | V.pointOrbitRank x = 0})
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) → V.data.a Z = 0 →
      V.intrinsicHeight Z ≤ (2+M.chartCost Z)^N := by
  obtain ⟨N,hN⟩ := h.flat_height hs hM
  refine ⟨N,fun Z hZ ha => hN Z ⟨?_,hZ⟩ ?_⟩
  · intro x hx
    have hh := (V.domain_isGreatest Z).2 ⟨x,hx,rfl⟩
    have hn : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
    exact le_antisymm (hh.trans ha.le) hn
  exact le_antisymm ((V.period_le_domain Z).trans ha.le) (Int.natCast_nonneg _)

theorem ArithmeticPointHeightBound.optimal_of_domain_le_two
    (h : V.ArithmeticPointHeightBound {x | V.pointOrbitRank x = 0})
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : IsClosed A)
    (ha : ∀ Y ∈ M.arithmeticInside A, V.data.a Y ≤ 2) : V.OptimalHeightBound A := by
  apply V.optimalHeightBound_of_proper hM hA
  obtain ⟨N,hN⟩ := h.zero_height hs hM
  refine ⟨N,fun Z hz Y hy hlt => hN Z hz.1.2 ?_⟩
  have hd := sdim_strictMono hs.1 hlt
  have he := hz.2 Y hy hlt
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at he
  have hb := ha Y hy
  have hp := V.period_le_domain Z
  have hn : 0 ≤ V.data.p Z := Int.natCast_nonneg _
  omega

end
end ZilberPink.Coordinates.Variation
