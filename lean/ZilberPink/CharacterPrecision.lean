import ZilberPink.CharacterCriterion
import ZilberPink.CharacterThreshold
import ZilberPink.Energy.Subpower

/-!
# Character descent for subpower data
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

omit [LocPathConnectedSpace B] in
theorem card_sites (x : B) : (D.X x).P.card = q := by
  have hh := Fintype.card_congr (D.atSite x)
  simpa using hh.symm

/-- A configuration bound at the marked point and on the entire truncation. -/
def HeightBound (K : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ x : B, (π x).val ∈ insert (π b.proj).val
    (Cutoff.depthRegion P W.cuspScale.ε W.cuspScale.R L) →
    PuncturedLine (D.X x).cover (D.X x).P (PathCover.point (D.X x).w) (K*(1+L))

end Family

/-- The data, including the base cover and the rank, can vary with the precision. -/
def UniformAt (K : ℝ) (m : ℕ) : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [LocPathConnectedSpace B] [T2Space B]
    (P : Finset ℂ) (q r d : ℕ) (D : Family B q) (π : B → punctured P) (hc : IsCoveringMap π)
    (b : (D.sheets ℤ).Total) (t : ℝ) (W : PuncturedLine (puncturedCover P (π b.proj)) P (PathCover.point (π b.proj)) t),
    Nonempty (D.Branches π) → Positive (D.X b.proj) r b.label → TraceOver (D.X b.proj) r b.label →
    (π ⁻¹' {π b.proj}).Finite → ReciprocalSign (D.atlas b π hc) (D.energy b r) →
    (D.fiber (D.reduced m b) π).ncard ≤ d → Characters.Bounds r q P.card d t (D.energy b r (D.start b)) K →
    D.HeightBound b W K →
    (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard ∧
      Bijective (D.reduce m b)

theorem uniform_precision :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (m : ℕ), C*K^58 < m → UniformAt K m := by
  obtain ⟨C,hC,h⟩ := polynomial_precision
  refine ⟨C,hC,fun K m hm => ?_⟩
  rintro B _ _ _ P q r d D π hc b t W ⟨H⟩ hb hr hp hf hd hk hl
  apply D.bijective_of_sign hc H b hb m d W hr hp hf hd
  let E := D.energy b r (D.start b)
  let T := D.depth b r d t P
  have hE : 0 < E := D.energy_pos b r hb _
  have hn := (ncard_pos (D.finite_reduced π b m H.npos hr hp)).mpr ⟨D.start (D.reduced m b),rfl⟩
  have ht : 1+8*E ≤ T := (wordDepth_bounds (gradientCost_pos H.npos).le (hn.trans_le hd) W.scale hE).2
  change ∀ x : B, _ → Family.Separates (D.X x) r m (2*T)
  intro x hx
  have hx' := hl (2*T) (by linarith only [ht,hE]) x hx
  refine ⟨_,hx',?_⟩
  rw [D.card_sites]
  exact h r q P.card d t E K _ _ W.scale hE hk hx'.scale le_rfl hm

open scoped Asymptotics

theorem eventually_uniform {ι : Type*} {l : Filter ι} (K : ι → ℝ) (m : ι → ℕ)
    (hm : Tendsto (fun i => (m i : ℝ)) l atTop) (hk : ∀ᶠ i in l, 1 ≤ K i)
    (ho : (fun i => Real.log (K i)) =o[l] (fun i => Real.log (m i))) :
    ∀ᶠ i in l, UniformAt (K i) (m i) := by
  obtain ⟨C,hC,h⟩ := uniform_precision
  exact (subpower_eventually hm hk ho C hC 58).mono fun i hi => h (K i) (m i) hi

end
end ZilberPink.Energy.Characters
