import ZilberPink.PointSeparatorClass
import ZilberPink.CMSweepConclusion

/-!
# The rational point test using a single bounded tensor

On arithmetic inputs every strict arithmetic point drop is tested.
The remaining condition only concerns isolated transcendental drops
with decreasing rank loss under arithmetic closure, in the specified
moving systems.
-/

namespace ZilberPink.Coordinates.PointSeparator

open Set CMSweep AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {S : ModelObj} {r : ℕ} (V : Variation S.M r)

def ArithmeticHeight (Y : Subvariety S.X) : Prop :=
  ∃ H : ℝ, ∀ x ∈ (Y : Set S.X), Chow.DefinedOverAlgebraics S.M.chow {x} →
    V.pointOrbitRank x < V.data.e Y → HasSeparator V Y H x

theorem arithmeticHeight_of_competitors (h : ArithmeticCompetitors V)
    (Y : Subvariety S.X) : ArithmeticHeight V Y := by
  obtain ⟨H,hH⟩ := V.boundedPairings_of_finite (h _ Y.isClosed)
  refine ⟨H,fun x hx ha he => ?_⟩
  have hm := sdim_strictMono S.smooth.1
  have hp : point x ∈ arithmeticInside S Y := ⟨singleton_subset_iff.mpr hx,ha⟩
  obtain ⟨Z,hZ,hxz,hz⟩ := exists_optimal_above sdim V.data.e (arithmeticInside S Y) (sdim Y)
    (fun _ h => hm.monotone h.1) (fun _ _ _ _ h => hm h) hp
  rw [Variation.source_defect_point] at hz
  exact of_detector V (hxz rfl) (drop_group V hZ.1.1 (hz.trans_lt he)) (hH hZ)

theorem arithmeticPoints_of_height {Y : Subvariety S.X} (h : ArithmeticHeight V Y) :
    V.BoundsArithmeticPoints Y := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨D,hD,hn,he⟩ := nonDense V Y H
  exact ⟨D,hD,hn,fun x hx ha ht => he x (hH x hx ha ht)⟩

def ArithmeticHeights : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (W : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X),
    Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _) → ArithmeticHeight W.V Y

theorem arithmeticHeights_iff : ArithmeticHeights ↔ ArithmeticPointBound :=
  ⟨fun h d q hq W Y ha => arithmeticPoints_of_height W.V (h d q hq W Y ha),
    fun h d q hq W Y _ => arithmeticHeight_of_competitors W.V
      (arithmeticPointBound_iff_competitors.mp h d q hq _ W.V) Y⟩

def TranscendentalHeight (hs : S.M.StableOverAlgebraics) (W : Variation S.M r) : Prop :=
  ∀ Y, W.data.p Y = sdim Y → ∃ H : ℝ, ∀ x ∈ lostRank hs W Y, HasSeparator W Y H x

variable (hs : S.M.StableOverAlgebraics)

theorem transcendentalHeight_of_finite (h : V.FiniteOptima) : TranscendentalHeight hs V := by
  intro Y _
  obtain ⟨H,hH⟩ := V.boundedPairings_of_finite (h _ Y.isClosed)
  refine ⟨H,fun x hx => ?_⟩
  have he := V.maximalDropsIn_optimal hx.1
  exact of_detector V (Z:=point x) rfl (drop_group V he.1 hx.1.2.1) (hH he)

theorem genericLoss_of_height (h : TranscendentalHeight hs V) : GenericLoss hs V := by
  intro Y hy
  obtain ⟨H,hH⟩ := h Y hy
  obtain ⟨D,hD,hn,he⟩ := nonDense V Y H
  exact fun hu => hn (hu.trans (closure_minimal (fun x hx => he x (hH x hx)) hD))

theorem rationalPointTest_iff : RationalPointTest ↔ ArithmeticHeights ∧ MovingComparison TranscendentalHeight :=
  ⟨fun h => ⟨arithmeticHeights_iff.mpr (arithmetic_of_points h),fun _ q hq W _ _ _ _ _ _ _ _ =>
      transcendentalHeight_of_finite W.V _ (h.finiteOptima q hq W.V)⟩,
    fun h => rationalPointTest_iff_loss.mpr ⟨arithmeticHeights_iff.mp h.1,fun d q hq W z hf hr hn h₁ h₂ h₃ h₄ =>
      genericLoss_of_height W.V _ (h.2 d q hq W z hf hr hn h₁ h₂ h₃ h₄)⟩⟩

end
end ZilberPink.Coordinates.PointSeparator
