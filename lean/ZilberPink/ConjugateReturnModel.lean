import ZilberPink.ArithmeticRetractBetti
import ZilberPink.HiggsScalarFiltered
import ZilberPink.GaugeGenericCriterion

/-!
# Encoding an unfiltered connection in the arithmetic descent criterion
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Filter Coordinates FilteredLine AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B : ℂ → Mat r} {V : Variation (model P) r}

def data (A : ℂ → Mat r) : FilteredLine.Data r := vectorData (fun _ => A)

theorem data_act (σ : ArithmeticAut) : act (data A) σ = data (conjugate σ A) :=
  (vectorData_act (fun _ => A) σ).symm

theorem data_regular (h : Regular P A) : RationalInParameter P (data A) :=
  (show RationalInParameter P (fun _ => A) from fun _ => h).vectorData

theorem data_defined (h : ArithmeticRegular P A) : Defined P (data A) := by
  rintro (_|i)
  · exact h
  exact ⟨0,0,by simp [isAlgebraic_zero],by simp [data,vectorData]⟩

theorem iso_iff (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) :
    Iso P (fun _ => 0) (data A) (data B) ↔
      ∃ F, Horizontal P A B F ∧ ∀ t ∉ P, (F t).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨F,hF,hd,_⟩ := h.vectorIso
    exact ⟨F,hF,hd⟩
  rintro ⟨F,hF,hd⟩
  have he : VectorIso P (fun _ => 0) A B := ⟨F,hF,hd,fun _ _ _ _ h => (lt_irrefl _ h).elim⟩
  exact he.vectorData (A := fun _ => A) (B := fun _ => B) ha hb

theorem model_iff (C : Realization V A) (ha : LogarithmicEnds P A) :
    ArithmeticConnection V ↔ ArithmeticModel P (fun _ => 0) (data A) := by
  constructor
  · rintro ⟨B,hB,hl,⟨D⟩⟩
    let J : Space P → Mat r := fun _ => 1
    have hJ : Retract.Flat V V J := fun x => (V.openPatch _ _ (V.covers x)).mono
      fun y hy => ⟨hy,hy,by simp only [J,mul_one,one_mul]⟩
    refine ⟨data B,data_defined hB,(iso_iff ha hl).mpr ⟨_,Retract.gauge_horizontal C D J hJ,fun t ht => ?_⟩⟩
    exact det_ne_zero_of_left_inverse (Retract.gauge_retract C D J J (fun _ => one_mul _) t ht)
  rintro ⟨T,ht,hT⟩
  have hh := hT.logarithmic ha
  obtain ⟨F,G,hf,hg,he⟩ := hT
  have hF (t) (ht : t ∉ P) : (F t).det ≠ 0 := det_ne_zero_of_right_inverse (he t ht).2
  exact ⟨T none,ht none,hh,⟨reframe (A := data A) C hf hF⟩⟩

theorem conjugate_analytic (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (C : Realization V A)
    (ha : LogarithmicEnds P A) (σ : ArithmeticAut) : AnalyticOnNhd ℂ (conjugate σ A) (PathCover.punctured P) :=
  fun _ ht => (data_regular ((C.regular_of_logarithmicEnds ha).conjugated hp σ)).analytic none ht

end
end ZilberPink.Fuchsian.ConjugateReturn
