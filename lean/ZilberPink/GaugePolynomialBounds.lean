import ZilberPink.GaugePolynomialBasic

/-!
# Composition and scalar conjugation of polynomially bounded comparisons
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open PlaneFlag
variable {Q R : PolMat r} {b d : ℕ} {z : ℂ}

def PolynomialBound (P : Finset ℂ) (F : ℂ → Mat r) (b : ℕ) :=
  ∃ Q, DegreeLE Q b ∧ ∀ z ∉ P, F z = evaluate Q z

theorem PolynomialBound.mul (h : PolynomialBound P F b) (k : PolynomialBound P G d) :
    PolynomialBound P (fun z => F z * G z) (b+d) := by
  obtain ⟨U,hu,hu'⟩ := h
  obtain ⟨W,hw,hw'⟩ := k
  exact ⟨U*W,hu.mul hw,fun z hz => by rw [evaluate_mul,← hu' z hz,← hw' z hz]⟩

theorem PolynomialBound.acted (h : PolynomialBound P F b) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) : PolynomialBound P (conjugate σ F) b := by
  obtain ⟨Q,hQ,he⟩ := h
  refine ⟨mapPol σ Q,map_degree _ hQ,fun z hz => ?_⟩
  rw [eval_mapPol,conjugate,conjugate,he _ (off_arithmetic hp σ.symm hz)]

def ComparisonBound (P : Finset ℂ) (A : ℂ → Mat r) (b : ℕ) :=
  ∀ (σ : ArithmeticAut) F, Horizontal P A (conjugate σ A) F → PolynomialBound P F b

theorem conjugate_cancel (σ : ArithmeticAut) (H : ℂ → Mat r) :
    conjugate σ.symm (conjugate σ H) = H := by
  funext t
  change σ.symm.toRingHom.mapMatrix (conjugate σ H (σ t)) = _
  rw [conjugate_apply]
  ext i j
  exact σ.symm_apply_apply _

theorem ComparisonBound.reverse {H : ℂ → Mat r} (h : ComparisonBound P H b)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {σ : ArithmeticAut} (hf : Horizontal P (conjugate σ H) H F)
    (hr : Regular P F) : PolynomialBound P F b := by
  have k := hf.conjugated hr hp σ.symm
  rw [conjugate_cancel] at k
  have hh := (h σ.symm _ k).acted hp σ
  rwa [show conjugate σ (conjugate σ.symm F) = F from conjugate_cancel σ.symm F] at hh

end FilteredLine
end
end ZilberPink.Fuchsian
