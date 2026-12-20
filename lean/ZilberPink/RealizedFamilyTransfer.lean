import ZilberPink.RealizedFamilyReturns
import ZilberPink.FramedReturnsConjugacy

/-!
# Returning to the common integral marking
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

variable {V : Variation (model P) r} {P' : Finset ℂ} {S : Set (Path x x)} {N : Mat r}

theorem tilted_match (hS : MovingTests P' x S) (hA : AnalyticOnNhd ℂ A (punctured P')) (hN : N.det ≠ 0)
    (h : ∀ γ ∈ S, returnMatrix A γ L = N⁻¹ * V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) * N) :
    Matches V x S A (L*N⁻¹) := by
  have hn := isUnit_iff_ne_zero.mpr hN
  intro γ hγ
  have ha : ∀ t, AnalyticAt ℂ A (γ t).val := by
    obtain ⟨y,f,_,_,he⟩ := hS
    intro t
    rw [← he _ hγ t]
    exact hA _ (f γ t).property
  rw [returnMatrix_mul ha _ _ (isUnit_nonsing_inv_det _ hn).ne_zero,h γ hγ,nonsing_inv_nonsing_inv _ hn]
  simp only [mul_assoc,mul_nonsing_inv_cancel_left _ _ hn,mul_nonsing_inv _ hn,mul_one]

theorem gram_cancel {G F : Mat r} (hN : N.det ≠ 0) (h : L.transpose * G * L = N.transpose * F * N) :
    (L*N⁻¹).transpose * G * (L*N⁻¹) = F := by
  have he := FlatForm.transform_unique N _ F hN h.symm
  rw [he,FlatForm.transform,transpose_mul]
  simp only [mul_assoc]

end RealizedFamily
end
end ZilberPink.Fuchsian
