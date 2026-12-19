import ZilberPink.CharacterBijection
import ZilberPink.CharacterDegree
import ZilberPink.CharacterFiniteReduction
import ZilberPink.CharacterIntegral
import ZilberPink.YGVariation

/-!
# A sufficient analytic criterion for equality of the two character coverings
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open scoped ContDiff

/-- Distributional subharmonicity of the negative reciprocal in plane charts. -/
def ReciprocalSign {Ω : Type*} [TopologicalSpace Ω] (A : PlaneAtlas Ω) (e : Ω → ℝ) : Prop :=
  ∀ (i : Ω) (f : ℂ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ (A.chart i).domain →
    (∀ z, 0 ≤ f z) → (∫ z, fderiv ℝ f z (gradient (Weak.reciprocal ∘ e ∘ (A.chart i).lift) z)) ≤ 0

open PathCover Hermitian Cut Motion MeasureTheory
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π)
    (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label) (m d : ℕ)
    {t : ℝ} (W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t)

namespace Family

variable [T2Space B]

include H hb in
theorem bijective_of_sign
    (hr : TraceOver (D.X b.proj) r b.label) (hp : (π ⁻¹' {π b.proj}).Finite)
    (hf : ReciprocalSign (D.atlas b π hc) (D.energy b r))
    (hd : (D.fiber (D.reduced m b) π).ncard ≤ d) (hs : D.EnoughPrecision b m d W r) :
    (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard ∧
      Bijective (D.reduce m b) := by
  borelize (D.system b).Total
  have hfin := D.finite_reduced π b m H.npos hr hp
  have hn := (ncard_pos hfin).mpr ⟨D.start (D.reduced m b),rfl⟩
  let A := D.atlas b π hc
  obtain ⟨ν,hν⟩ := PlaneAtlas.exists_flux_of_sign (D.regular_energy H b hb A (fun _ => rfl))
    (D.energy_pos b r hb) hf
  obtain ⟨h,h'⟩ := D.degree_eq_of_flux hc H b hb m d W hν (hn.trans_le hd) hfin hd hs
  exact ⟨h,h',D.bijective_of_equal_degree b π hc (fun z : ℤ => (z : ZMod (2^m))) h hfin h'⟩

end Family

end
end ZilberPink.Energy.Characters
