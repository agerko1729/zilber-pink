import ZilberPink.MotionRealizationValues
import ZilberPink.LogDegreeVariation

/-!
# One normalized realization of bounded degree per variation
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x : punctured P}
    {A B : ℂ → Mat r} {V W : Variation (model P) r} {d f : Fin r → ℤ}
    (C : Realization V A) (D : Realization W B) (hA : NormalSplit P A d) (hB : NormalSplit P B f)

open Equations.Filtered PlaneFlag

structure BoundedModel (V : Variation (model P) r) where
  degree : Fin r → ℤ
  coeff : ℂ → Mat r
  realization : Realization V coeff
  normalized : NormalSplit P coeff degree
  bound : ∀ i, |degree i| ≤ (r:ℤ)*(3*P.card+2)
  numerator : PolMat r
  clears : ∀ t ∉ P, numerator.map (Polynomial.evalRingHom t) = poles P t • coeff t
  small : ∀ i j, (numerator i j).natDegree ≤ P.card + 2*r*(3*P.card+2)

theorem exists_boundedModel (V : Variation (model P) r) : Nonempty (BoundedModel V) := by
  obtain ⟨D⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let F : Global V (line_curve P) := D.frame
  obtain ⟨N,hn,hN⟩ := (F.presentation D.regular D.invertible).some.numerator
  exact ⟨⟨D.degree,F.connection,F.realization,normalSplit_of_splitting D,degree_bound D,N,hN,hn⟩⟩

def chosenModel (V : Variation (model P) r) : BoundedModel V := (exists_boundedModel V).some

/-- The value set and its distinguished central reading for any loop.
The coefficients of the normalized equation can be complex. -/
def readings (V : Variation (model P) r) (x : punctured P) (γ : Path x x) : Set ℂ × ℂ :=
  let K := chosenModel V
  (movingValues K.realization K.normalized γ,(V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace)

theorem readings_eq (γ : Path x x) :
    readings V x γ = (movingValues C hA γ,(V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace) :=
  Prod.ext (movingValues_eq_of_traces _ C _ hA (fun _ _ => rfl) γ) rfl

theorem readings_congr (h : V.EqualLoopTraces W) : readings V = readings W := by
  funext x γ
  apply Prod.ext
  · exact movingValues_eq_of_traces _ _ _ _ h γ
  change (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace =
    (W.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace
  rw [V.loopMatrices_path,W.loopMatrices_path]
  exact h _ _

theorem omitsDisks_iff_readings : OmitsDisks V x ↔
    ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S, ¬ FillsDisk (readings V x γ).1 (readings V x γ).2 :=
  omitsDisks_iff_one (chosenModel V).realization (chosenModel V).normalized

theorem countableTraces_iff_readings : CountableTraces V x ↔
    ∀ γ : Path x x, (readings V x γ).1.Countable :=
  (countableTraces_iff_one (chosenModel V).realization (chosenModel V).normalized).trans
    (countableMotion_iff_values _ _)

end
end ZilberPink.ScottMotion
