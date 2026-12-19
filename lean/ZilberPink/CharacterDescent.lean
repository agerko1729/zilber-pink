import ZilberPink.CharacterPrecision
import ZilberPink.CharacterStabilizer
import ZilberPink.CharacterProduct
import ZilberPink.ParameterMarked

/-!
# Full stabilizer equality starting with a pure integral variation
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

include H in
theorem stabilizer_of_variation
    (V : Variation (model (D.X b.proj).P) r)
    (hV : 0 < V.data.p (whole (Space (D.X b.proj).P)))
    (htr : ∀ a, (V.loopMatrices (classicalLine _) (D.X b.proj).w a).trace = (b.label a : ℂ))
    (hp : (π ⁻¹' {π b.proj}).Finite) (hf : ReciprocalSign (D.atlas b π hc) (D.energy b r))
    (hd : (D.fiber (D.reduced m b) π).ncard ≤ d) {K : ℝ}
    (hk : Characters.Bounds r q P.card d t (AffineLine.wholeEnergy V (D.X b.proj).w) K)
    (hl : D.HeightBound b W K) (hm : UniformAt K m) :
    (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard ∧
      D.stabilizer b = D.stabilizer (D.reduced m b) ∧
      ∃ e : (D.system b).Total ≃ₜ (D.system (D.reduced m b)).Total, ⇑e = D.reduce m b := by
  let X := D.X b.proj
  obtain ⟨χ,hr,hb,he⟩ := initial_character X V hV
  have hc' : χ = b.label := funext fun a => Int.cast_injective (α := ℂ) ((hr.tr a).symm.trans (htr a))
  subst χ
  have hk' : Characters.Bounds r q P.card d t (D.energy b r (D.start b)) K := by
    change Characters.Bounds r q P.card d t (value X r b.label) K
    rwa [he]
  obtain ⟨hh,he',hu⟩ := hm B P q r d D π hc b t W ⟨H⟩ hb (integral_character X V hr) hp hf hd hk' hl
  exact ⟨hh,he',D.stabilizer_eq m b hu.1,D.homeomorphic m b hu⟩

omit [LocPathConnectedSpace B] [T2Space B] in
theorem heightBound_of_equations (hq : 0 < q) {s : ℕ} {A K : ℝ} (hA : 0 ≤ A)
    (hK : Equation.heightCost P.card s t A ≤ K)
    (he : ∀ x, Equation.Marked P s A (π x) (D.X x)) : D.HeightBound b W K := by
  intro L hL x hx
  have hn : (D.X x).P.Nonempty := Finset.card_pos.mp ((D.card_sites x).symm ▸ hq)
  exact (he x).scale W hA hK hn hL hx

end Family

end
end ZilberPink.Energy.Characters
