import ZilberPink.GaugeCorrectionConjugate
import ZilberPink.LineJetGerm
import ZilberPink.GaugeLineRealized

/-!
# Forgetting the bracket in a global filtered comparison

One global invertible horizontal matrix preserving the
coordinate filtration suffices. A different matrix
can then be used to respect the bracket as well.
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Matrix Coordinates AffineLine
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B : Data r}

def vectorData (A : Data r) : Data r := fun k => k.elim (A none) (fun _ _ => 0)

theorem vectorData_act (A : Data r) (σ : ArithmeticAut) : vectorData (act A σ) = act (vectorData A) σ := by
  funext k z
  cases k with
  | none => rfl
  | some i => exact (map_zero σ.toRingHom.mapMatrix).symm

theorem vectorData_bracket (A : Data r) (z : ℂ) (u v : Vec r) : bracket (vectorData A) z u v = 0 := by
  simp [bracket,vectorData]

theorem RationalInParameter.vectorData (h : RationalInParameter P A) : RationalInParameter P (vectorData A) := by
  rintro (_|i)
  · exact h none
  exact Regular.constant _ _

def VectorIso (P : Finset ℂ) (a : Fin r → ℤ) (A B : ℂ → Mat r) : Prop :=
  ∃ F, Horizontal P A B F ∧ (∀ z ∉ P, (F z).det ≠ 0) ∧ ∀ z ∉ P, upper a (F z)

theorem Iso.vectorIso (h : Iso P a A B) : VectorIso P a (A none) (B none) := by
  obtain ⟨F,_,hf,_,hi⟩ := h
  exact ⟨F,hf.horizontal,fun z hz => det_ne_zero_of_right_inverse (hi z hz).2,hf.filtered⟩

theorem VectorIso.vectorData (h : VectorIso P a (A none) (B none))
    (hA : LogarithmicEnds P (A none)) (hB : LogarithmicEnds P (B none)) :
    Iso P a (vectorData A) (vectorData B) := by
  obtain ⟨F,hf,hn,hu⟩ := h
  have hg := hf.inverse hn
  refine ⟨F,fun z => (F z)⁻¹,⟨hf.regular_of_logarithmicEnds hA hB,hf,hu,?_⟩,
    ⟨hg.regular_of_logarithmicEnds hB hA,hg,fun z hz => LineJet.upper_inverse (hn z hz) (hu z hz),?_⟩,
    fun z hz => ⟨nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn z hz)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn z hz))⟩⟩
  all_goals intro z _ u v; rw [vectorData_bracket,vectorData_bracket,mulVec_zero]

variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
    {c : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.iso_iff_vector (h : Presents D c U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    Iso P c U (act U σ) ↔ VectorIso P c (U none) (conjugate σ (U none)) := by
  refine ⟨Iso.vectorIso,fun hv => ?_⟩
  obtain ⟨H,hF,_⟩ := h.2.2
  have hl : LogarithmicEnds P (act U σ none) := H.conjugate_logarithmicEnds h.2.1 hp σ
  obtain ⟨F,G,hf,hg,he⟩ := hv.vectorData (A := U) (B := act U σ) h.2.1 hl
  have hn (t) (ht : t ∉ P) : (F t).det ≠ 0 := det_ne_zero_of_right_inverse (he t ht).2
  let C := reframe (A := vectorData U) H hf hn
  apply h.iso (h.correct_conjugate hp σ C ?_)
  intro x p
  have ht := reframe_filtration (A := vectorData U) H hf hn x p
  exact ht.trans ((congrArg (Set.image (F (coord x)).mulVec) (hF x p)).trans
    (hf.steps hg (coord_notMem x) (he _ (coord_notMem x)).2 p))

theorem Presents.arithmetic_iff_vectorData (h : Presents D c U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ W, Presents D c W ∧ Defined P W) ↔ ArithmeticModel P c (vectorData U) := by
  rw [h.exists_iff_model,arithmeticModel_iff_invariant hp h.1,arithmeticModel_iff_invariant hp h.1.vectorData]
  apply forall_congr'
  intro σ
  rw [← vectorData_act,h.iso_iff_vector hp σ]
  exact ⟨fun k => k.vectorData (A := U) (B := act U σ) h.2.1
    (h.2.2.choose.conjugate_logarithmicEnds h.2.1 hp σ),Iso.vectorIso⟩

end
end ZilberPink.Fuchsian.FilteredLine
