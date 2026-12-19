import ZilberPink.TannakianCompletion
import ZilberPink.TannakianCoefficients
import ZilberPink.AAIPi

/-!
# Complex and dyadic functions of monodromy come from the same integral functions
-/

namespace ZilberPink.Coordinates.Variation

open Trace Arithmetic Tannakian
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (x : X)

theorem castFun_entry (i : Tannakian.Index r) :
    castFun ℂ (entry (V.integerPiMatrices x) i) = entry (V.piMatrices (M.point x)) i :=
  funext fun g => congrArg (fun A : Mat r => A i.2.1 i.2.2)
    (V.integerPiMatrices_cast x (if i.1 then g else g⁻¹))

theorem castFun_trace :
    castFun ℂ (fun g => (V.integerPiMatrices x g).trace) = matrixTrace (V.piMatrices (M.point x)) := by
  funext g
  change (Int.castRingHom ℂ) _ = _
  rw [AddMonoidHom.map_trace,V.integerPiMatrices_cast]
  rfl

theorem entry_eta (i : Tannakian.Index r) :
    entry (V.dyadicPi x) i ∘ eta (M.Loops x) = castFun ℚ_[2] (entry (V.integerPiMatrices x) i) := by
  funext g
  change dyadic _ (if i.1 then eta _ g else (eta _ g)⁻¹) _ _ = _
  rw [← map_inv,← apply_ite,dyadic_eta]
  rfl

theorem matrixTrace_eta :
    matrixTrace (V.dyadicPi x) ∘ eta (M.Loops x) =
      castFun ℚ_[2] (fun g => (V.integerPiMatrices x g).trace) := by
  funext g
  change (dyadic _ _).trace = (Int.castRingHom ℚ_[2]) _
  rw [dyadic_eta,AddMonoidHom.map_trace]

theorem continuous_entry (i : Tannakian.Index r) : Continuous (entry (V.dyadicPi x) i) := by
  have h := (dyadic_continuous (V.integerPiMatrices x)).matrix_elem i.2.1 i.2.2
  obtain ⟨b,i,j⟩ := i
  cases b
  · exact h.comp continuous_inv
  · exact h

theorem continuous_matrixTrace : Continuous (matrixTrace (V.dyadicPi x)) :=
  continuous_finsetSum Finset.univ fun i _ => (dyadic_continuous (V.integerPiMatrices x)).matrix_elem i i

theorem dyadic_character_mem {s : ℕ} (W : Variation M s)
    (h : matrixTrace (W.piMatrices (M.point x)) ∈ coefficients (V.piMatrices (M.point x))) :
    matrixTrace (W.dyadicPi x) ∈ coefficients (V.dyadicPi x) := by
  apply completed_of_complex _ (V.continuous_entry x) (W.continuous_matrixTrace x) _ _
    (V.entry_eta x) (W.matrixTrace_eta x)
  simp only [castFun_trace,castFun_entry]
  exact h

end
end ZilberPink.Coordinates.Variation
