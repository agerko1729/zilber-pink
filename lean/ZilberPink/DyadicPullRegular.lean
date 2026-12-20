import ZilberPink.DyadicPullOmitted
import ZilberPink.DyadicPullCharacter
import ZilberPink.TransvectionSparse
import ZilberPink.ABKLine
import ZilberPink.SpectrumPullRegular

/-! Ordinary nonconstant regular maps between arithmetic punctured lines preserve and reflect the dyadic test. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Arithmetic

variable {P Q : Finset ℂ} {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
  (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hq : ∀ z ∈ Q, IsAlgebraic ℚ z)

include hf hp hq in
theorem algebraic_substitution (hQ : 1 < Q.card) (hn : ∃ u v, f u ≠ f v) :
    ∃ F : PlaneFunction P Q, F.Algebraic ∧ F.substitution.onModel = f := by
  obtain ⟨e,he⟩ := LineSubstitution.exists_of_regular hf
  let E : PlaneFunction P Q := ⟨e.num,e.den,e.nonzero,e.values⟩
  have hE (x) : E.val (AffineLine.coord x) = AffineLine.coord (f x) := he x
  obtain ⟨x,y,h⟩ := hn
  have hk : E.val (planePoint x).val ≠ E.val (planePoint y).val := by
    change E.val (AffineLine.coord x) ≠ E.val (AffineLine.coord y)
    rw [hE,hE]; exact coord_injective.ne h
  obtain ⟨F,hF,hv⟩ := E.exists_algebraic hp hq hQ ⟨_,_,hk⟩
  exact ⟨F,hF,funext fun t => coord_injective ((hv _ (coord_notMem t)).trans (hE t))⟩

theorem finite_traceOrbit_pullback_iff {r : ℕ} (V : Variation (model Q) r)
    {x : Space P} {y : Space Q} (hx : IsAlgebraic ℚ (planePoint x).val)
    (hy : IsAlgebraic ℚ (planePoint y).val) (hn : ∃ u v, f u ≠ f v) :
    (traceOrbit (AffineLine.galoisAction hp hx) (matrixTrace ((V.pullback hf).dyadicPi x))).Finite ↔
      (traceOrbit (AffineLine.galoisAction hq hy) (matrixTrace (V.dyadicPi y))).Finite := by
  rcases le_or_gt Q.card 1 with hQ|hQ
  · have h := V.finite_monodromy_of_period_zero (smooth Q) (constantPeriods_of_card_le_one hQ V)
    exact iff_of_true ((V.pullback hf).finite_dyadic_of_finite_monodromy (smooth P)
      (AffineLine.galoisAction_apply_continuous hp hx) ((h (f x)).subset (V.pullback_monodromyGroup_le hf x)))
      (V.finite_dyadic_of_finite_monodromy (smooth Q) (AffineLine.galoisAction_apply_continuous hq hy) (h y))
  obtain ⟨F,hF,rfl⟩ := algebraic_substitution hf hp hq hQ hn
  have h := F.substitution_iff hp hq hF hx V (F.substitution.dense_of_nonconstant hn) hy
  rw [stable_character_iff _ _ hp hx,stable_character_iff _ _ hq hy] at h
  exact h

theorem hodgeReturns_pullback_iff {r : ℕ} (V : Variation (model Q) r)
    {x : Space P} {y : Space Q} (hx : IsAlgebraic ℚ (planePoint x).val)
    (hy : IsAlgebraic ℚ (planePoint y).val) (hn : ∃ u v, f u ≠ f v) :
    HodgeReturns hp hx (V.pullback hf) ↔ HodgeReturns hq hy V := by
  rw [←finite_traceOrbit_iff_hodgeReturns,←finite_traceOrbit_iff_hodgeReturns]
  exact finite_traceOrbit_pullback_iff hf hp hq V hx hy hn

end
end ZilberPink.RiemannCover
