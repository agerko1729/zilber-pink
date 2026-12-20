import ZilberPink.ProjectiveBranchesReturn
import ZilberPink.EllipticMotionFiber
import ZilberPink.EllipticMotionCountable
import ZilberPink.MotionRestrictionLoops
import ZilberPink.EllipticMotionSites

/-!
# Bounding conjugate return spectra by the continuations of one projective germ
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

variable {A : ℂ → Mat 2} {p q : Polynomial ℂ}
namespace RelativeWitness

variable (H : RelativeWitness A p q x)

open ScottMotion ConjugateReturn Equations Equations.Filtered ProjectiveBranches
variable {V : Variation (AffineLine.model P) 2}

include H in
theorem countable_spectra (C : Realization V A) (hA : LogarithmicEnds P A) (hx : x ∉ P) :
    ∃ K : Set ℂ, K.Countable ∧ ∀ (τ : ArithmeticAut) (y : punctured (P.image τ)),
      spectrumAt (P.image τ) y.val (conjugate τ A) ⊆ K := by
  let u := ratio p q x
  let f := vector H.slope
  have hf : AnalyticAt ℂ f u := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact H.slope_analytic.neg
    · exact analyticAt_const
  have hn : f u ≠ 0 := fun h => one_ne_zero (congrFun h 1 : (1:ℂ) = 0)
  obtain ⟨B,hB,hreg,hr⟩ := countable_returns hf hn
  let M := ⋃ j ∈ B, fiber H.slope u j
  have hm : M.Countable := hB.biUnion fun j hj => countable_fiber H.slope_analytic.continuousAt
    H.slope_zero H.slope_moving (hreg j hj).1.continuousAt (hreg j hj).2
  refine ⟨Matrix.trace '' M,hm.image _,?_⟩
  intro τ y
  have ha := C.regular_of_logarithmicEnds hA
  have hc := analytic_conjugates ha τ
  obtain ⟨Q,hQ,hx',hJ,hder⟩ := H.good_sites hx τ
  let z : punctured Q := ⟨τ x,hx'⟩
  have hq : AnalyticOnNhd ℂ (conjugate τ A) (punctured Q) := fun t ht => hc t (fun h => ht (hQ h))
  rw [spectrumAt_change hc y (Restriction.inc hQ z),←Restriction.spectrum hQ hc z]
  rintro _ ⟨w,γ,he,rfl⟩
  have he' : w = z := Subtype.ext he
  subst w
  obtain ⟨W,hW,hd,hh⟩ := H.partner ha hx τ
  have hi : Agrees z.val (row W) (f ∘ movedRatio τ p q) := by
    filter_upwards [hh] with t ht
    change W t 1 0 * 1 = W t 1 1 * -H.slope (movedRatio τ p q t)
    rw [mul_one,ht,mul_neg]
  obtain ⟨j,hj,hg⟩ := hr γ hJ hder (H.at_center τ) hq hW hd hi
  refine ⟨_,mem_iUnion₂.mpr ⟨j,hj,?_,hg⟩,return_trace hq hd γ⟩
  exact det_square C hA hx hQ (y:=z) rfl hd γ

include H in
theorem omitsDisks (C : Realization V A) (hA : LogarithmicEnds P A) (hx : x ∉ P) (w : punctured P) :
    OmitsDisks V w := by
  obtain ⟨_,hK,h⟩ := H.countable_spectra C hA hx
  exact omits_of_countable C hA hK h w

end RelativeWitness
end EllipticMotion
end
end ZilberPink.Fuchsian
