import ZilberPink.FilteredPolynomialForm
import ZilberPink.FlatFormPresentation

/-!
# A necessary and sufficient polynomial test for the filtered data
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

namespace Filtered

variable {N Q B : PolMat r} {t : ℂ} {a : Fin r → ℤ} {w : ℤ}

structure Conditions (a : Fin r → ℤ) (w : ℤ) (D : Polynomial K) (N : PM r K) (e : ℕ)
    (Q B : PM r K) : Prop where
  constant : B.det = Polynomial.C (B.det.coeff 0)
  form : formOp D (D^e) N Q = 0
  drop : ∀ i j, a i < a j - 1 → dropOp D N B i j = 0
  pair : ∀ i j, w < a i + a j → pairOp Q B i j = 0

theorem filtered_iff (ha : Clears P 1 N A) :
    FilteredData P a w A e Q B ↔
      Conditions a w (polePolynomial P) N e Q B ∧ (evaluate B 0).det ≠ 0 := by
  have hq := clears_overPoles P e Q
  constructor
  · intro h
    refine ⟨⟨?_,(form_iff ha hq).mp h.horizontal,?_,?_⟩,h.basis 0⟩
    · apply Polynomial.eq_C_of_natDegree_eq_zero
      by_contra he
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_root B.det (Polynomial.degree_ne_of_natDegree_ne he)
      exact h.basis x ((evaluate_det B x).trans hx)
    · intro i j hij
      apply coefficient_zero (P := P)
      intro t ht
      rw [eval_drop ha ht (h.basis t),Matrix.smul_apply,h.drop t ht i j hij,smul_zero]
    intro i j hij
    apply coefficient_zero (P := P)
    intro t ht
    rw [eval_pair hq ht,Matrix.smul_apply,h.orthogonal t ht i j hij,smul_zero]
  rintro ⟨he,h₀⟩
  have hb (t : ℂ) : (evaluate B t).det ≠ 0 := by
    rw [evaluate_det,he.constant,Polynomial.eval_C] at h₀ ⊢
    exact h₀
  refine ⟨hb,(form_iff ha hq).mpr he.form,?_,?_⟩
  · intro t ht i j hij
    have hk := eval_of_zero (he.drop i j hij) t
    rw [eval_drop ha ht (hb t),Matrix.smul_apply] at hk
    exact (smul_eq_zero.mp hk).resolve_left (mul_ne_zero ((poles_ne_zero P t).mpr ht) (hb t))
  intro t ht i j hij
  have hk := eval_of_zero (he.pair i j hij) t
  rw [eval_pair hq ht,Matrix.smul_apply] at hk
  exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero _ ((poles_ne_zero _ _).mpr ht))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
