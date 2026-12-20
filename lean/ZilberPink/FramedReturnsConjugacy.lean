import ZilberPink.FirstMonodromyReturn
import ZilberPink.InfinitesimalFramed

/-!
# Conjugating the returns by a constant change of marking
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open Matrix DiskFlow
open scoped unitInterval
variable {D : Set ℂ} {x : D} {γ : Path x x}

theorem Along.rightMultiply {U : I → Mat r} (h : Along (LinearAt A) γ U) (N : Mat r) :
    Along (LinearAt A) γ (fun t => U t * N) := by
  intro t
  obtain ⟨J,hJ,hU⟩ := h t
  exact ⟨fun z => J z * N,hJ.mono (fun _ hz => (hz.mul_const N).congr_deriv (mul_assoc _ _ _)),
    hU.mono fun _ he => congrArg (· * N) he⟩

theorem returnMatrix_mul (hA : ∀ t, AnalyticAt ℂ A (γ t).val) (L N : Mat r) (hn : N.det ≠ 0) :
    returnMatrix A γ (L * N) = N⁻¹ * returnMatrix A γ L * N := by
  by_cases h : ∃ f, Along (LinearAt A) γ f ∧ f 0 = L
  · obtain ⟨U,hU,h₀⟩ := h
    rw [returnMatrix_eq hA hU h₀, returnMatrix_eq hA (hU.rightMultiply N) (congrArg (· * N) h₀),Matrix.mul_inv_rev]
    simp only [mul_assoc]
  have hh : ¬ ∃ f, Along (LinearAt A) γ f ∧ f 0 = L * N := by
    rintro ⟨U,hU,h₀⟩
    exact h ⟨_,hU.rightMultiply N⁻¹,by simp only [h₀,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one]⟩
  simp only [returnMatrix,dif_neg h,dif_neg hh,mul_zero,zero_mul]

end Infinitesimal
end
end ZilberPink.Fuchsian
