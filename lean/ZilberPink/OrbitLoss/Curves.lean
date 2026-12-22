import ZilberPink.OrbitLoss.Factors
import ZilberPink.OrbitLoss.Separation
import ZilberPink.RationalCurves.ShortLists

/-!
# The two finiteness problems on a smooth curve

Use one list representing the variation at every point, split by
adjoint Hodge level. Keep the stationary summand in both parts.
The higher-level part requires finiteness of all strict drops.
The lower-level part requires finiteness only at threshold two.
On a punctured line it suffices to test its short exceptional loci.
-/

namespace ZilberPink.Coordinates

namespace OrbitLoss

open WeightedVariation IrreducibleFactors PairLoss Set Classical
noncomputable section

variable {B : ModelObj} {r : ℕ}
local notation "W" => WeightedVariation B.M 0
local notation "Y" => whole B.X

def higherSlots (L : List W) (C : W) : Finset W :=
  L.toFinset.filter (fun U => ¬ LevelAtMostOne (B := B) U.V) ∪ {C}

def lowerSlots (L : List W) (C : W) : Finset W :=
  L.toFinset.filter (fun U => LevelAtMostOne (B := B) U.V) ∪ {C}

theorem finiteOptima_iff_levels (V : Variation B.M r) (hd : sdim Y ≤ 1)
    {z : B.X} (L : List W) (C : W)
    (hh : ∀ U ∈ L, ¬ LevelAtMostOne (B := B) U.V → Higher (B := B) z U 1)
    (hc : C.V.data.p Y = 0)
    (he : SpinSweep.Preserves (B := B) V.asWeighted (sum (L ++ [C]))) :
    V.FiniteOptima ↔
      (strictDrops (B := B) (sum (higherSlots (B := B) L C).toList).V).Finite ∧
        (sum (lowerSlots (B := B) L C).toList).V.FiniteOptima := by
  let H := L.toFinset.filter (fun U => ¬ LevelAtMostOne (B := B) U.V)
  let K := L.toFinset.filter (fun U => LevelAtMostOne (B := B) U.V)
  let U := sum (higherSlots (B := B) L C).toList
  let T := sum (lowerSlots (B := B) L C).toList
  have hH : ∀ A ∈ H, Higher (B := B) z A 1 := by
    intro A ha
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp ha
    exact hh A (List.mem_toFinset.mp h) h'
  have hK : ∀ A ∈ K, LevelAtMostOne (B := B) A.V :=
    fun _ ha => (Finset.mem_filter.mp ha).2
  have heq : H ∪ K ∪ {C} = (L ++ [C]).toFinset := by
    ext A
    by_cases h : LevelAtMostOne (B := B) A.V <;> simp [H, K, h]
  have hu : {x | V.pointOrbitRank x + 2 ≤ V.data.a Y} =
      strictDrops (B := B) U.V ∪ {x | T.V.pointOrbitRank x + 2 ≤ T.V.data.a Y} := by
    ext x
    have h := two_iff (B := B) x H K {C} hH hK (stationary (B := B) x C hc)
    rw [heq, score_list (le_whole _) (L ++ [C])] at h
    change 2 ≤ loss (sum (L ++ [C])) (point x) Y ↔
      0 < loss U (point x) Y ∨ 2 ≤ loss T (point x) Y at h
    simp only [loss, ← he.orbit, Variation.domain_point] at h
    change 2 ≤ V.data.a Y - V.pointOrbitRank x ↔ _ at h
    change V.pointOrbitRank x + 2 ≤ V.data.a Y ↔
      U.V.pointOrbitRank x < U.V.data.a Y ∨ T.V.pointOrbitRank x + 2 ≤ T.V.data.a Y
    omega
  change V.FiniteOptima ↔ (strictDrops (B := B) U.V).Finite ∧ T.V.FiniteOptima
  rw [V.finiteOptima_iff_loss_two (B := B) hd, T.V.finiteOptima_iff_loss_two (B := B) hd,
    hu, finite_union]

/-- On a punctured line the lower-level test on this same list
reduces to the minimal loci on at most three slots. -/
theorem lower_line_iff_short {P : Finset ℂ} {z : AffineLine.Space P}
    (L : List (WeightedVariation (AffineLine.model P) 0)) (C : WeightedVariation (AffineLine.model P) 0)
    (hn : ∀ U ∈ L, NeatFactor (B := LineProduct.base P) z U)
    (hc : C.V.data.p (whole (AffineLine.Space P)) = 0) :
    (sum (lowerSlots (B := LineProduct.base P) L C).toList).V.FiniteOptima ↔
      ∀ H ⊆ lowerSlots (B := LineProduct.base P) L C, (PairProjector.shortLoss H).Finite := by
  let K := lowerSlots (B := LineProduct.base P) L C
  have hs : ∀ U ∈ K.toList, 0 < U.V.data.p (whole (AffineLine.Space P)) →
      SimpleMoving (B := LineProduct.base P) z U := by
    intro U hU hp
    rcases Finset.mem_union.mp (Finset.mem_toList.mp hU) with hz | hz
    · have ht := hn U (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
      exact ⟨ht.full, AffineLine.unipotentGenerators_of_neat _ _ ht.neat, ht.simple, ht.size z, hp⟩
    rw [Finset.mem_singleton.mp hz, hc] at hp
    exact (lt_irrefl _ hp).elim
  simpa only [Finset.toList_toFinset] using PairProjector.finite_iff_short K.toList z hs

/-- This subpower count includes all strict orbit drops. It does
not establish finiteness as the cutoff tends to infinity. -/
theorem count_strict (V : Variation B.M r) {z : B.X} (hn : MonodromyLevelAbove (B := B) V z 1)
    (hd : sdim Y ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      let S := {x ∈ strictDrops (B := B) V | (V.intrinsicHeight (point x) : ℝ) ≤ T}
      S.Finite ∧ (S.ncard : ℝ) ≤ C*T^ε := by
  obtain ⟨C, hC, h⟩ := V.count_intrinsic hd ε hε
  refine ⟨C, hC, fun T hT => ?_⟩
  intro S
  obtain ⟨hf, hb⟩ := h T hT
  have hs : S ⊆ {x | V.highOrbitLoss x ∧ (V.intrinsicHeight (point x) : ℝ) ≤ T} := by
    rintro x ⟨hx, ht⟩
    refine ⟨?_, ht⟩
    change V.pointOrbitRank x < V.data.a Y at hx
    have hl := ne_one_of_level V hn (point x)
    rw [Variation.domain_point] at hl
    unfold Variation.highOrbitLoss
    rw [Variation.domain_point]
    omega
  exact ⟨hf.subset hs, (Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans hb⟩

end
end OrbitLoss

namespace BKU

open WeightedVariation IrreducibleFactors OrbitLoss DomainQuotient
noncomputable section

/-- For a fixed variation on a smooth curve, at exactly the levels
and properness in `BKU.Conjecture`, both tests are necessary and
together they suffice. The equivalence leaves the two finiteness assertions open. -/
theorem neat_curve_iff_levels {B : ModelObj} {r : ℕ}
    (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hi : Γ ≤ D.atlas.integralIdentityGroup B.smooth z)
    (hf : Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0) (hn : NeatLevel Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg B.smooth)) (hd : sdim (whole B.X) ≤ 1) :
    ∃ (L : List (WeightedVariation B.M 0)) (C : WeightedVariation B.M 0),
      (∀ U ∈ L, NeatFactor (B := B) z U) ∧ C.V.data.p (whole B.X) = 0 ∧
        SpinSweep.Preserves (B := B) D.atlas.asWeighted (sum (L ++ [C])) ∧
        ((maximalMembers (atypical D.atlas hg)).Finite ↔
          (strictDrops (B := B) (sum (higherSlots (B := B) L C).toList).V).Finite ∧
            (sum (lowerSlots (B := B) L C).toList).V.FiniteOptima) := by
  obtain ⟨L, C, hL, hc, he⟩ := neat_list (B := B) (hn.mono hg)
  have hh : ∀ U ∈ L, ¬ LevelAtMostOne (B := B) U.V → Higher (B := B) z U 1 :=
    fun U h h' => ⟨(hL U h).full, (hL U h).simple, h'⟩
  have hl := D.atlas.arithmeticLevel_of_connected B.smooth z hi hf
  exact ⟨L, C, hL, hc, he, (maximal_iff_finiteOptima_curve (B := B) D.atlas hg hl hp hd).trans
    (finiteOptima_iff_levels (B := B) D.atlas hd L C hh hc he)⟩

end
end BKU
end ZilberPink.Coordinates
