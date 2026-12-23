import ZilberPink.GaugePolynomialCriterion

/-!
# Bounded polynomial gauges to an arithmetic presentation
-/

/-!
## Giving bounded polynomial gauges finite coefficient vectors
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

def polyFormat (b : ℕ) : Format := (fun _ => 0,b+1)

theorem encode_poly (U : Bool → PolMat r) (hu : ∀ i, DegreeLE (U i) b) :
    ∃ w : Idx Bool r (b+1) → ℂ, ∀ i, family P (fun _ => 0) w i = evaluate (U i) := by
  refine ⟨fun s => (U s.1 s.2.1 s.2.2.1).coeff s.2.2.2.val,fun i => ?_⟩
  funext t
  ext j k
  simp only [family,pow_zero,div_one]
  change _ = (U i j k).eval t
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hu i j k)),← Fin.sum_univ_eq_sum_range]

theorem decode_poly (w : Idx Bool r (b+1) → ℂ) (i : Bool) :
    ∃ Q, DegreeLE Q b ∧ family P (fun _ => 0) w i = evaluate Q := by
  let Q : PolMat r := fun j k => ∑ l : Fin (b+1), Polynomial.monomial l.val (w (i,j,k,l))
  refine ⟨Q,fun j k => Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_,?_⟩
  · exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp l.isLt)
  funext z
  ext j k
  simp only [family,pow_zero,div_one]
  change _ = Polynomial.evalRingHom z (Q j k)
  simp [Q]

theorem witness_polynomial (h : Iso P a A B) (k : ComparisonBound P (A none) b)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut)
    (he : ∀ z ∉ P, B none z = conjugate σ (A none) z) : ∃ w, Witness P a A B (polyFormat b) w := by
  obtain ⟨F,G,f,g,hi⟩ := h
  obtain ⟨Q,hQ,hq⟩ := k σ F (fun z hz => by rw [← he z hz];exact f.horizontal z hz)
  obtain ⟨R,hR,hr⟩ := k.reverse hp (σ := σ) (fun z hz => by rw [← he z hz];exact g.horizontal z hz) g.regular
  let T : Bool → PolMat r := fun u => cond u Q R
  have ht : ∀ i, DegreeLE (T i) b := by rintro (_|_);exact hR;exact hQ
  obtain ⟨w,hw⟩ := encode_poly (P := P) T ht
  refine ⟨w,?_⟩
  simp only [Witness,polyFormat,hw]
  exact ⟨f.congr (regular_polynomial Q) hq,g.congr (regular_polynomial R) hr,fun z hz => by
    change evaluate R z * evaluate Q z = 1 ∧ evaluate Q z * evaluate R z = 1
    rw [← hq z hz,← hr z hz];exact hi z hz⟩

end FilteredLine
end
end ZilberPink.Fuchsian

/-! ## Arithmetic presentations -/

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
