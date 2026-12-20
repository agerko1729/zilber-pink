import ZilberPink.IrredFactorsArithmetic
import ZilberPink.IrredFactorsGain

/-!
# A non-density test for complex inputs with a bound from the dimension of their arithmetic envelope
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

/-- The list has length at most twice one plus the dimension of the
smallest arithmetic input containing the complex input. -/
def EnvelopeTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (z : A.X) (Y : Subvariety A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup →
      K.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) → (∀ T ∈ K, Factor (B:=A) z T) →
      sdim (hb.envelope Y) < (sum K).V.data.a Y → ¬ (Y : Set A.X) ⊆ closure (exceptional (B:=A) hb Y (sum K).V)

theorem envelope_of_points (h : RationalPointTest) : EnvelopeTest :=
  fun _ q hq _ Y K _ _ _ _ _ => not_dense_exceptional _ Y (h.finiteOptima q hq (sum K).V)

variable {d : ℕ} (h : EnvelopeTest) (ht : RationalSweep.ArithmeticTest)
include h ht

theorem on_principal (p : PrimeChart.Pol d) (hp : p ≠ 0) (q : RationalPolynomial d)
    (hq : q ≠ 0) (he : rationalMap d q = p) (hb : (obj p hp).M.StableOverAlgebraics)
    (W : WeightedVariation (obj p hp).M 0) (hm : HasMonodromyRanks W) (Y : Subvariety (obj p hp).X) :
    ¬ PointExcess.Dense False W.V Y (cutoff (B:=obj p hp) hb Y) := by
  subst p
  intro hd
  obtain ⟨z,hF,hR,_⟩ := hm
  have hl := one_le_cutoff (B:=obj _ hp) hb Y
  obtain ⟨hr,hp',_⟩ := (hd.mono hl).ranks
  rw [dimension] at hp'
  obtain ⟨K,hk,hn,hT,hK⟩ := dense_factors (B:=obj _ hp) (U:=W) hF (hR z) (by omega) (by omega) hd
  have ha : 0 ≤ sdim (hb.envelope Y) := Int.natCast_nonneg _
  have hu : sdim (hb.envelope Y) < (sum K).V.data.a Y := by
    obtain ⟨u,_,_,hh⟩ := hK.nonempty
    have hh' : 0 ≤ (sum K).V.pointOrbitRank u := Filtered.rank_nonneg _ _
    rw [Variation.source_defect_sdim] at hh
    unfold cutoff at hh
    omega
  have hs : K.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) := by
    unfold cutoff at hn
    omega
  exact h d q hq z Y K (by omega) hk hs hT hu (dense_exceptional hb Y (ht.drops hb _ _ (hb.envelope_defined Y)) hK)

end
end ZilberPink.Coordinates.IrreducibleFactors
