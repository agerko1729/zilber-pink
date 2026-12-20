import ZilberPink.GaugePolynomialFormat

/-!
# Bounded polynomial gauges to an arithmetic presentation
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

def PolynomialIso (P : Finset ℂ) (a : Fin r → ℤ) (A B : Data r) (b : ℕ) :=
  ∃ Q R : PolMat r, DegreeLE Q b ∧ DegreeLE R b ∧ R*Q = 1 ∧ Q*R = 1 ∧
    Arrow P a A B (evaluate Q) ∧ Arrow P a B A (evaluate R)

theorem PolynomialIso.iso (h : PolynomialIso P a A B b) : Iso P a A B := by
  obtain ⟨Q,R,_,_,he,he',h,h'⟩ := h
  exact ⟨_,_,h,h',fun z _ => by simp only [← evaluate_mul,he,he',eval_one,and_self]⟩

theorem inv_poly (hQ : DegreeLE Q b) (hR : DegreeLE R b)
    (he : ∀ z ∉ P, evaluate Q z * evaluate R z = 1) : Q*R = 1 := by
  have hc := nodes_card P 0 b
  refine polynomial_ext (hQ.mul hR) degree_one (S := nodes P 0 b) (by omega) fun z hz => ?_
  rw [evaluate_mul,eval_one,he z (nodes_off P 0 b z hz)]

theorem polynomial_of_witness {w} (h : Witness P a A B (polyFormat b) w) : PolynomialIso P a A B b := by
  obtain ⟨Q,hQ,hq⟩ := decode_poly (P := P) w true
  obtain ⟨R,hR,hr⟩ := decode_poly (P := P) w false
  simp only [Witness,polyFormat,hq,hr] at h
  exact ⟨Q,R,hQ,hR,inv_poly hR hQ (fun t ht => (h.2.2 t ht).1),
    inv_poly hQ hR (fun t ht => (h.2.2 t ht).2),h.1,h.2.1⟩

theorem polynomial_descent {e : Option (Fin r) → ℕ} {n : ℕ}
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : Fits P e n A)
    (hc : ComparisonBound P (A none) b) (h : ArithmeticModel P a A) :
    ∃ B, ArithmeticFits P e n B ∧ PolynomialIso P a A B b := by
  obtain ⟨c,he⟩ := ha
  let S := {u : Coeffs r n → ℂ | ∃ w, Witness P a A (family P e u) (polyFormat b) w}
  have hS : AffineTest.Test S := comparison_test P a (polyFormat b) e A
  have hd (σ : ArithmeticAut) : σ ∘ c ∈ S := by
    have h₀ (i) (z) (hz : z ∉ P) : act A σ i z = family P e (σ ∘ c) i z := by
      rw [← conjugate_family P e c hp,act,conjugate,conjugate,he i _ (off_arithmetic hp σ.symm hz)]
    exact witness_polynomial ((h.invariant hp σ).trans (Iso.congr h₀)) hc hp σ (fun z hz => (h₀ none z hz).symm)
  obtain ⟨_,_,y,hy,_,w,hw⟩ := GaugeDescent.specialize_tuple c (fun _ : Unit => S) (fun _ => hS) (fun σ => ⟨(),hd σ⟩)
  exact ⟨family P e y,⟨y,hy,fun _ _ _ => rfl⟩,polynomial_of_witness hw⟩

end FilteredLine
end
end ZilberPink.Fuchsian
