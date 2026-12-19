import ZilberPink.CharacterDescent
import ZilberPink.DirichletIterationSign

/-!
# Stabilizer equality on a bounded line family with a positive integral variation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Hermitian Cut Motion MeasureTheory
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π)
    (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label) (m d : ℕ)
    {t : ℝ} (W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t)

namespace Family

variable [T2Space B]
open Coordinates Coordinates.AffineLine

include hc H in
theorem stabilizer_of_positive_variation
    (V : Variation (model (D.X b.proj).P) r)
    (hV : 0 < V.data.p (whole (Space (D.X b.proj).P)))
    (htr : ∀ a, (V.loopMatrices (classicalLine _) (D.X b.proj).w a).trace = (b.label a : ℂ))
    (hp : (π ⁻¹' {π b.proj}).Finite)
    (hd : (D.fiber (D.reduced m b) π).ncard ≤ d) {K : ℝ}
    (hk : Characters.Bounds r q P.card d t (AffineLine.wholeEnergy V (D.X b.proj).w) K)
    (hl : D.HeightBound b W K) (hm : UniformAt K m) :
    (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard ∧
      D.stabilizer b = D.stabilizer (D.reduced m b) ∧
      ∃ e : (D.system b).Total ≃ₜ (D.system (D.reduced m b)).Total, ⇑e = D.reduce m b := by
  let X := D.X b.proj
  obtain ⟨χ,hr,hb,_⟩ := initial_character X V hV
  have hc' : χ = b.label := funext fun a => Int.cast_injective (α := ℂ) ((hr.tr a).symm.trans (htr a))
  subst χ
  exact D.stabilizer_of_variation hc H b m d W V hV htr hp (D.reciprocalSign hc H b hb) hd hk hl hm

end Family

end
end ZilberPink.Energy.Characters
