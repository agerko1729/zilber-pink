import ZilberPink.BKUFillingSources
import ZilberPink.BKUSmallRoute

/-!
# The residual point estimate after accounting for full period sources
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Classical AffinePrincipal IrreducibleFactors WeightedVariation

variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics)
    (L : List (WeightedVariation B.M w)) {Y : Subvariety B.X}

/-- Retain every summand represented by an arithmetic pullback from
a stable source of full period dimension. This includes the case
where the given system already has full period dimension. -/
def fillingFactors := L.filter (fun U => decide (FillingSource hb U))

private theorem filling_subset : fillingFactors hb L ⊆ L := by
  intro U hu
  exact (List.mem_filter.mp hu).1

private theorem filling_specials : (sum (fillingFactors hb L)).V.ArithmeticSpecials (B:=B) := by
  apply FillingSource.arithmetic (hb:=hb)
  apply FillingSource.list
  exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

/-- All residual losses on a closed input disappear unless the
remaining contribution exceeds both one and a fiber dimension. -/
theorem residual_empty_of_filling_gap
    (hr : (sum L).V.data.a Y - (sum (fillingFactors hb L)).V.data.a Y ≤
      max 1 (sdim (hb.envelope Y) - (sum (fillingFactors hb L)).V.data.p (hb.envelope Y))) :
    (sum L).V.residualDrops hb Y = ∅ := by
  have h : (sum L).V.LocalHodgeRepresentation (sum (fillingFactors hb L)).V :=
    representation_sum _ fun _ hu => (quotient_of_mem (filling_subset hb L hu)).representation
  exact h.residual_empty_of_period_gap hb (filling_specials hb L) hr

/-- One bounded projector per residual point suffices. Its first
factor must have no source of the indicated kind, and contribute
a loss beyond its partner alone (or be the partner itself). -/
def NonfillingBound (Y : Subvariety B.X) : Prop :=
  ∃ N, ∀ x ∈ (sum L).V.residualDrops hb Y,
    ∃ U ∈ L, ¬ FillingSource hb U ∧ ∃ T ∈ L, 0 < PairLoss.directed U T (point x) Y ∧
      GradingProjector.Cert (M:=B) (U.plus T).V x N ((U.plus T).V.data.a Y - 1)

/-- The new arithmetic estimate is open. The length and the
threshold for the loss use the envelope of the input. -/
def ResidualNonfillingEstimate : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (z : A.X) (Y : Subvariety A.X) (L : List (WeightedVariation A.M 0)), 0 < d → L.Nodup →
      L.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) → (∀ T ∈ L, Factor (B:=A) z T) →
      (∃ T ∈ L, ¬ SpinProduct.FullTernary (A:=A) T.V) →
      sdim (hb.envelope Y) < (sum L).V.data.a Y →
      max 1 (sdim (hb.envelope Y) - (sum (fillingFactors (B:=A) hb L)).V.data.p (hb.envelope Y)) <
        (sum L).V.data.a Y - (sum (fillingFactors (B:=A) hb L)).V.data.a Y →
      NonfillingBound (B:=A) hb L Y

theorem rational_iff_nonfilling :
    RationalPointTest ↔ ArithmeticEstimate ∧ ResidualNonfillingEstimate := by
  constructor
  · intro h
    refine ⟨(rational_iff_residual_drops.mp h).1,?_⟩
    intro d q hq A ha z Y L _ _ _ _ _ _ _
    obtain ⟨N,hN⟩ := outside_of_finite (B:=A) ha L _ (filling_subset (B:=A) ha L)
      (filling_specials (B:=A) ha L) Y (h.finiteOptima q hq (sum L).V _ Y.isClosed)
    refine ⟨N,fun x hx => ?_⟩
    have hl := hx.2.1
    obtain ⟨U,hu,hn,T,ht,hp,hc⟩ := (hN x hx).pair (by omega)
    exact ⟨U,hu,fun hg => hn (List.mem_filter.mpr ⟨hu,decide_eq_true hg⟩),T,ht,hp,hc⟩
  rintro ⟨ha,h⟩
  refine rational_iff_residual_drops.mpr ⟨ha,?_⟩
  intro d q hq A hb z Y L hd hn hl hf ht hr
  by_cases he : (sum L).V.residualDrops (B:=A) hb Y = ∅
  · refine ⟨0,fun x hx => ?_⟩
    rw [he] at hx
    exact hx.elim
  have hg := lt_of_not_ge fun hi => he (residual_empty_of_filling_gap (B:=A) hb L hi)
  obtain ⟨N,hN⟩ := h d q hq z Y L hd hn hl hf ht hr hg
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨U,hu,_,T,ht',_,hc⟩ := hN x hx
  exact ⟨U,hu,T,ht',hc⟩

/-- Integral conjugate traces are still an open premise. -/
theorem conjecture_iff_nonfilling_of_traces (h : TubeModel.IntegralConjugateTraces) :
    BKU.Conjecture ↔ ArithmeticEstimate ∧ ResidualNonfillingEstimate :=
  (BKU.conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces h)).trans rational_iff_nonfilling

end
end ZilberPink.Coordinates.PairProjector
