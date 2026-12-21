import ZilberPink.BKUJointOptima
import ZilberPink.BKUJointSimple
import ZilberPink.FrozenPowerPeriod
import ZilberPink.TRArithmetic

/-!
# Stationary factors carry the entire envelope gain under simple moving monodromy
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation Classical
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
local notation "W" => WeightedVariation B.M w

/-- This criterion does not require simplicity when the domain is
small. In the other case both hypotheses concern the restriction
on a stable smooth open of the envelope. -/
def RetainsMotion (U : W) : Prop :=
  U.V.data.a (hb.envelope Y) ≤ 1 ∨
    ∃ (T : Spread.OpenModel B hb (hb.envelope Y)) (z : T.obj.X),
      NoProperRationalIdeal (lieSpace ((U.V.pullback T.regular).rational_algebraicMonodromy z)) ∧
      (U.V.pullback T.regular).OrbitFromMonodromy

theorem period_zero_of_remaining {U : W} (h : RetainsMotion hb Y U) (hr : 0 < remainder hb Y U) :
    U.V.data.p Y = 0 := by
  have hn : 0 ≤ U.V.data.p Y := Int.natCast_nonneg _
  by_contra hne
  have hp : 0 < U.V.data.p Y := by omega
  unfold remainder at hr
  rcases h with h | ⟨T,z,hs,hm⟩
  · have ht := (U.V.restrictedMonodromyRank_bounds Y).1
    omega
  have he := U.V.restrictedMonodromyRank_of_simple_envelope hb T hs hm hp
  omega

def stationary (L : List W) : List W := L.filter fun U => decide (U.V.data.p Y = 0)

theorem mem_stationary (L : List W) (U : W) : U ∈ stationary Y L ↔ U ∈ L ∧ U.V.data.p Y = 0 := by
  simp [stationary]

private theorem period_zero (L : List W) (hp : ∀ U ∈ L, U.V.data.p Y = 0) : (sum L).V.data.p Y = 0 := by
  induction L with
  | nil => exact (sum ([] : List W)).frozenList_period_zero [] Y
  | cons U L ih =>
    let P := AnchorSpread.piece B Y
    have he (V : W) : (pullback P.regular V).V.data.p (whole P.B.X) = V.V.data.p Y :=
      (V.V.pullback_period P.regular B.smooth _).trans (congrArg V.V.data.p P.image_of_whole)
    have hh := ShortPower.period_fixed_plus (pullback P.regular (sum L)) (pullback P.regular U)
      ((he U).trans (hp U List.mem_cons_self))
    change (U.plus (sum L)).V.data.p Y = 0
    rw [←he,pullback_plus,hh,he]
    exact ih fun T ht => hp T (List.mem_cons_of_mem _ ht)

theorem stationary_period (L : List W) : (sum (stationary Y L)).V.data.p Y = 0 :=
  period_zero Y _ fun U h => ((mem_stationary Y L U).mp h).2

variable (L : List (WeightedVariation B.M w)) (h : ∀ U ∈ L, RetainsMotion hb Y U)

include h in
theorem remaining_stationary : remaining hb Y L ⊆ stationary Y L := by
  intro U hU
  obtain ⟨hu,hr⟩ := (mem_remaining hb Y L U).mp hU
  exact (mem_stationary Y L U).mpr ⟨hu,period_zero_of_remaining hb Y (h U hu) hr⟩

include h in
theorem gain_stationary : gain hb Y L = gain hb Y (stationary Y L) :=
  gain_eq_of_retained hb Y (fun _ hu => ((mem_stationary Y L _).mp hu).1) (remaining_stationary hb Y L h)

include h in
theorem optimum_stationary {A : Set B.X} (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hy : Y ∈ optima (sum L).V.data.e (inside A)) :
    Y ∈ optima (sum (stationary Y L)).V.data.e (inside (hb.envelope Y : Set B.X)) ∧
      (sum (stationary Y L)).V.data.p Y = 0 :=
  ⟨optimum_retained hb Y L (fun _ hu => ((mem_stationary Y L _).mp hu).1) (remaining_stationary hb Y L h) ha hy,
    stationary_period Y L⟩

end
end ZilberPink.Coordinates.JointCentralizer
