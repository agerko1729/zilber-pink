import ZilberPink.InfinitesimalMobile
import ZilberPink.ConstantRankLeaves

/-!
# Local monodromy on a family of normalized split logarithmic connections
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open Module ConstantRank
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {g : Z → Space d l} {u : Z → Fin l → ℂ} {a : Z} {x : punctured P}

def punctures (u : Z → Fin l → ℂ) (a : Z) := Finset.univ.image (u a)

structure OnProfile (g : Z → Space d l) (u : Z → Fin l → ℂ) (a : Z) : Prop where
  distinct : Injective (u a)
  frame : (framePart (g a)).det ≠ 0
  denominator : scalarPart (g a) = polePolynomial (punctures u a)
  normal : NormalSplit (punctures u a) (fun t => system d l (g a,t)) d

def returns (S : Set (Path x x)) (g : Z → Space d l) := loopTuple S (system d l) framePart ∘ g

/-- One finite tuple of loops and one integer polynomial matrix
work on a whole neighborhood, even though the punctures move. -/
theorem stratum_kernel (hg : AnalyticAt ℂ g a) (hu : ContinuousAt u a) (he : punctures u a = P)
    (hs : ∀ᶠ b in 𝓝 a, OnProfile g u b) (x : punctured P) :
    ∃ (S : Set (Path x x)) (_ : Fintype S), ∀ᶠ b in 𝓝 a,
      MovingTests (punctures u b) x S ∧ AnalyticAt ℂ (returns S g) b ∧
        (fderiv ℂ (returns S g) b).toLinearMap.ker = (tangentMap g x.val b).ker := by
  obtain ⟨S,hS,ht⟩ := exists_moving_tests (u a) hs.self_of_nhds.distinct he x
  letI := hS.fintype
  refine ⟨S,inferInstance,?_⟩
  filter_upwards [hu.eventually ht,hg.eventually_analyticAt,hs] with b hb hA hB
  have hc : (punctures u b).card = l := by rw [punctures,Finset.card_image_of_injective _ hB.distinct,Finset.card_fin]
  exact ⟨hb,moving_pullback hb hA hB.frame hB.denominator hc hB.normal⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
