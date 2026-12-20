import ZilberPink.LineJetCriterion
import ZilberPink.LineJetLength

/-! Only one truncation length is needed in the ratios when the degree and
denominator exponents of the rational coefficients are bounded. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates
noncomputable section

namespace LineJet

variable {P : Finset ℂ} {r l : ℕ} {x : ℂ} {A : Data r}

def shortList (r l : ℕ) : Finset (Test r) := by
  classical
  exact insert .form (insert .operation (Finset.univ.image fun j => .flag j l))

def Flow.ShortRatios (F : Flow A x) (a : Fin r → ℤ) (Q : Mat r) (l : ℕ) :=
  OrbitDescent.ConfigurationRatios
    (fun t : {t // t ∈ shortList r l ∧ F.configuration a Q t ≠ 0} => F.configuration a Q t.val)

def ShortJointRatios (a : Fin r → ℤ) (A : Data r) (x : ℂ) (l : ℕ) : Prop :=
  ∃ (F : Flow A x) (Q : Mat r), Q.det ≠ 0 ∧ F.ShortRatios a Q l

theorem Flow.shortRatios_iff {F : Flow A x} {a : Fin r → ℤ} {Q : Mat r} :
    F.ShortRatios a Q l ↔ ∀ σ : ArithmeticAut, ∃ M : Mat r, M.det ≠ 0 ∧ ∀ t ∈ shortList r l,
      OrbitDescent.LineMoves (F.configuration a Q t) (OrbitDescent.conjugate σ (F.configuration a Q t)) M := by
  let H := fun t : {t // t ∈ shortList r l ∧ F.configuration a Q t ≠ 0} => F.configuration a Q t.val
  have hn : ∀ t, H t ≠ 0 := fun t => t.property.2
  change OrbitDescent.ConfigurationRatios H ↔ _
  rw [OrbitDescent.configurationRatios_iff_move H hn]
  constructor
  · intro h σ
    obtain ⟨M,hM,hm⟩ := h σ
    refine ⟨M,hM,fun t hshort => ?_⟩
    by_cases ht : F.configuration a Q t = 0
    · rw [ht]
      refine ⟨1,one_ne_zero,?_⟩
      rw [map_zero,one_smul]
      funext i w
      exact (map_zero σ).symm
    exact hm ⟨t,hshort,ht⟩
  intro h σ
  obtain ⟨M,hM,hm⟩ := h σ
  exact ⟨M,hM,fun t => hm t.val t.property.1⟩

theorem uniform_short_iff (a : Fin r → ℤ) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (e : Option (Fin r) → ℕ) (n : ℕ) :
    ∃ l : ℕ, 0 < l ∧ ∀ A, Fits P e n A → (JointRatios a A x ↔ ShortJointRatios a A x l) := by
  obtain ⟨l,hl,hu⟩ := exists_length a hx e n
  refine ⟨l,hl,fun A hA => ?_⟩
  constructor
  · rintro ⟨F,Q,hQ,hr⟩
    refine ⟨F,Q,hQ,Flow.shortRatios_iff.mpr fun σ => ?_⟩
    obtain ⟨M,hM,hm⟩ := Flow.ratios_iff.mp hr σ
    exact ⟨M,hM,fun t _ => hm t⟩
  rintro ⟨F,Q,hQ,hr⟩
  refine ⟨F,Q,hQ,Flow.ratios_iff.mpr fun σ => ?_⟩
  obtain ⟨M,hM,hm⟩ := Flow.shortRatios_iff.mp hr σ
  have hB := hA.acted hp σ
  obtain ⟨G⟩ := exists_flow hB.regular hx
  have he := F.ode σ G hA.regular hp hx hq
  have hf := hu A (act A σ) hA hB F G M hM fun j => by
    rw [← F.flagTensor_conjugate a G he j l]
    exact hm (.flag j l) (by simp [shortList])
  refine ⟨M,hM,?_⟩
  rintro (_|_|⟨j,k⟩)
  · exact hm .form (by simp [shortList])
  · exact hm .operation (by simp [shortList])
  change OrbitDescent.LineMoves (F.flagTensor a j k) (OrbitDescent.conjugate σ (F.flagTensor a j k)) M
  rw [F.flagTensor_conjugate a G he]
  exact F.jets_of_upper a G hM hf j k

end LineJet

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P} {x : ℂ}

theorem arithmetic_iff_shortRatios (D : V.MonodromySplit (smooth P) z) (b : Fin D.s → ℤ)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    ∃ l : ℕ, 0 < l ∧ ∀ U, Presents D b U → BoundedFrame P U → RigidAt b U x →
      ((∃ W, Presents D b W ∧ Defined P W) ↔ LineJet.ShortJointRatios b U x l) := by
  obtain ⟨l,hl,ht⟩ := LineJet.uniform_short_iff b hp hx hq (fun _ => 1)
    (PlaneVariation.operationBound D.s P.card + 1)
  exact ⟨l,hl,fun U h hb hr => (h.arithmetic_iff_jointRatios hp hx hq hr).trans (ht U hb)⟩

end
end ZilberPink.Fuchsian.FilteredLine
