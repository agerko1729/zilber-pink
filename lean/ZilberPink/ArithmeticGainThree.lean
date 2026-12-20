import ZilberPink.ArithmeticGainFinite
import ZilberPink.AndreParametersOptima

/-!
# From non-density to finiteness for three independent elliptic factors

A proper optimum inside a proper component of the exceptional set must have
orbit dimension zero and codimension at most one in that component. The
finiteness theorem for simultaneous CM divisors then applies.
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I : Type} [Finite I] {S : ModelObj} {W : WeightedVariation S.M 1}
    {f : I → S.X → Space twice} (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))
include P hf

theorem Parameters.finite_optima_of_boundsDrops {Y : Subvariety S.X}
    (h : W.V.BoundsDrops Y) (ha : W.V.data.a Y ≤ 3) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  letI := S.M.noetherian
  obtain ⟨D,hD,hdy,hd⟩ := h
  let T := optima W.V.data.e (inside (Y : Set S.X))
  have hc (C : Subvariety S.X) (hC : C ∈ maximalMembers (inside D)) :
      {Z ∈ T | Z ≤ C}.Finite := by
    have hcy : C < Y := show (C : Set S.X) ⊂ (Y : Set S.X) from lt_of_le_of_lt hC.1 hdy
    by_cases htwo : W.V.data.a C ≤ 2
    · exact (P.finite_optima_of_domain_le_two hf htwo).subset fun _ h =>
        optimal_restrict h.1 h.2 hcy.le
    refine ((P.finite_cm_divisors hf (Y:=C) (by omega)).insert C).subset ?_
    rintro Z ⟨hZ,hzc⟩
    by_cases he : Z = C
    · exact Or.inl he
    have h₁ := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hzc he)
    have h₂ := sdim_strictMono S.smooth.1 hcy
    have h₃ : W.V.data.a Z - sdim Z < W.V.data.a Y - sdim Y :=
      hZ.2 Y Subset.rfl (lt_of_le_of_lt hzc hcy)
    have hn : 0 ≤ W.V.data.a Z := Int.natCast_nonneg _
    exact Or.inr ⟨hzc,by omega,by omega⟩
  refine (((finite_maximalMembers_inside hD).biUnion hc).insert Y).subset fun Z hZ => ?_
  by_cases he : Z = Y
  · exact Or.inl he
  have hl := lt_of_le_of_ne (show Z ≤ Y from hZ.1) he
  obtain ⟨C,hC,hzc⟩ := exists_maximal_inside hD (hd Z hl.le (hZ.2 Y Subset.rfl hl))
  exact Or.inr (mem_iUnion₂.mpr ⟨C,hC,hZ,hzc⟩)

end
end ZilberPink.Legendre.Factors
