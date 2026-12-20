import ZilberPink.GaugePolynomialTest

/-!
# Certifying polynomial comparisons at finitely many nonsingular points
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

variable {M N : Numerators r} {S : Finset ℂ}

theorem degree_one : DegreeLE (1 : PolMat r) b := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem identities_of_nodes (hm : Numerator P A M) (hn : Numerator P B N)
    (hd : BoundedBy M d) (hd' : BoundedBy N d) (hQ : DegreeLE Q b) (hR : DegreeLE R b)
    (hs : ∀ t ∈ S, t ∉ P) (hc : P.card + d + 2*b < S.card)
    (ht : ∀ t ∈ S, Along a A B (evaluate Q) (evaluate R) t) :
    Identities P a M N Q R := by
  refine ⟨?_,?_,?_,?_⟩
  · apply polynomial_ext (hR.mul hQ) degree_one (S := S) (by omega)
    intro t hz
    rw [evaluate_mul,eval_one]
    exact (ht t hz).2.2.left
  · intro i j hij
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective (p := fun t => t ∈ S))
    · exact fun t => (ht t.val t.property).2.2.forward.1 i j hij
    have h := hQ i j
    simpa only [Fintype.card_coe] using (show (Q i j).natDegree < S.card by omega)
  · have h₁ := hQ.deriv.smul (denominator_degree P)
    have h₂ := ((hd' none).mul hQ).sub ((hQ.mul (hd none)).mono (by omega))
    apply polynomial_ext (h₁.mono (show _ ≤ P.card + d + 2*b by omega)) (h₂.mono (by omega)) hc
    exact fun t hz => (differential_eval hm hn (hs t hz)).mpr (ht t hz).1
  intro i
  have h₁ := hQ.mul (hd (some i))
  apply polynomial_ext (h₁.mono (show _ ≤ d+2*b by omega)) (op_degree hd' hQ i) (S := S) (by omega)
  exact fun t hz => (operation_eval hm hn (hs t hz)).mpr
    ((operation_iff _).mpr (ht t hz).2.2.forward.2) i

def AtNodes (a : Fin r → ℤ) (A B : Data r) (b : ℕ) (S : Finset ℂ) :=
  ∃ Q R : PolMat r, DegreeLE Q b ∧ DegreeLE R b ∧ ∀ z ∈ S, Along a A B (evaluate Q) (evaluate R) z

theorem poly_iff_nodes (hm : Numerator P A M) (hn : Numerator P B N)
    (hd : BoundedBy M d) (hd' : BoundedBy N d) (hs : ∀ t ∈ S, t ∉ P) (hc : P.card + d + 2*b < S.card) :
    PolyTest P a M N b ↔ AtNodes a A B b S := by
  constructor
  · rintro ⟨Q,R,hQ,hR,h,k⟩
    have hf := h.arrow hm hn
    have hg := k.arrow hn hm
    refine ⟨Q,R,hQ,hR,fun z hz => ?_⟩
    let ht := hs z hz
    refine ⟨hf.horizontal z ht,hg.horizontal z ht,?_,?_,⟨hf.filtered z ht,hf.preserves z ht⟩,
      hg.filtered z ht,hg.preserves z ht⟩
    · rw [← evaluate_mul,h.1,eval_one]
    rw [← evaluate_mul,k.1,eval_one]
  rintro ⟨Q,R,hQ,hR,h⟩
  exact ⟨Q,R,hQ,hR,identities_of_nodes hm hn hd hd' hQ hR hs hc h,
    identities_of_nodes hn hm hd' hd hR hQ hs hc (fun t ht => (h t ht).symm)⟩

end FilteredLine
end
end ZilberPink.Fuchsian
