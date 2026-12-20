import ZilberPink.CuspFaceCurve
import ZilberPink.CuspFaceConclusion

/-!
# Reducing the Legendre square to approximation of individual algebraic values
-/

namespace ZilberPink.Legendre

open Coordinates AffineLine AtInfinity Polynomial Set
noncomputable section

namespace CuspFace

/-- Separation of every fixed algebraic nonsingular-modulus value from
singular moduli on the scale of the principal conjugate. -/
def NonCMSeparation : Prop :=
  ∀ c : ℂ, IsAlgebraic ℚ c → c ∉ jInvariant '' exceptional → Avoids c

theorem NonCMSeparation.avoids (h : NonCMSeparation) {c : ℂ} (hc : IsAlgebraic ℚ c) : Avoids c := by
  by_cases he : c ∈ jInvariant '' exceptional
  · exact avoids_singular he
  exact h c hc he

private theorem root_algebraic {p : Polynomial ℂ} (h : ∀ i, IsAlgebraic ℚ (p.coeff i))
    {c : ℂ} (hc : c ∈ p.roots) : IsAlgebraic ℚ c := by
  let f := algebraMap (algebraicClosure ℚ ℂ) ℂ
  have hp : p ∈ (mapRingHom f).rangeS :=
    (mem_map_rangeS _).mpr fun i => ⟨⟨p.coeff i,mem_algebraicClosure_iff.mpr (h i)⟩,rfl⟩
  obtain ⟨q,hq⟩ := hp
  change q.map f = p at hq
  have hn : q ≠ 0 := by intro hh; simp [← hq,hh] at hc
  have ha : IsAlgebraic (algebraicClosure ℚ ℂ) c := by
    refine ⟨q,hn,?_⟩
    rw [aeval_def,eval₂_eq_eval_map,hq]
    exact isRoot_of_mem_roots hc
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  exact (show IsIntegral ℚ c from isIntegral_trans c ha.isIntegral).isAlgebraic

theorem NonCMSeparation.regularInfinity (h : NonCMSeparation) {P : Bivar} (hP : P ≠ 0) (hp : Algebraic P) :
    RegularInfinity P := by
  refine ⟨hP,fun σ => ?_⟩
  rw [leading_twist]
  refine distant_of_roots (Polynomial.map_ne_zero (leadingCoeff_ne_zero.mpr hP)) fun _ hc =>
    h.avoids (root_algebraic ?_ hc)
  intro i
  rw [coeff_map]
  exact ((hp (P.natDegree,i)).isIntegral.map σ.toRingHom.toRatAlgHom).isAlgebraic

end CuspFace

namespace PeriodSquare

open CuspFace

theorem arithmeticCurves_of_nonCMSeparation (h : NonCMSeparation) : ArithmeticCurves := by
  intro Y hY ha _
  obtain ⟨P,hp,he⟩ := exists_j_equation (L.regular_fst L) (L.regular_snd L) hY
  obtain ⟨Q,hq,hf⟩ := exists_j_equation (L.regular_snd L) (L.regular_fst L) hY
  obtain ⟨R,hR,hR',hr⟩ := exists_algebraic hp
  obtain ⟨S,hS,hS',hs⟩ := exists_algebraic hq
  refine finite_simultaneous_of_regularInfinity (h.regularInfinity hR hR') (h.regularInfinity hS hS') ?_ ?_ hY ha
  · exact fun z hz => hr _ _ (exceptional_j_algebraic hz.2.1) (exceptional_j_algebraic hz.2.2) (he z hz.1)
  exact fun z hz => hs _ _ (exceptional_j_algebraic hz.2.2) (exceptional_j_algebraic hz.2.1) (hf z hz.1)

theorem zilberPink_of_nonCMSeparation (h : NonCMSeparation) :
    Variation.PullbackZilberPink (A:=plane) pair :=
  arithmeticCurves_iff_pullbacks.mp (arithmeticCurves_of_nonCMSeparation h)

end PeriodSquare
end
end ZilberPink.Legendre
