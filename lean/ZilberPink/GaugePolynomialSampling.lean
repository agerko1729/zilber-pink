import ZilberPink.GaugePolynomialTest
import ZilberPink.GaugePolynomialBounds

/-!
# Enough integer nodes remain after deleting all punctures
-/

/-!
## Certifying polynomial comparisons at finitely many nonsingular points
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

/-! ## Counting the remaining nodes -/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open PlaneFlag
variable {Q R : PolMat r} {b d : ℕ} {z : ℂ}

def nodes (P : Finset ℂ) (d b : ℕ) : Finset ℂ :=
  ((Finset.range (2*P.card+d+2*b+1)).image (Nat.cast : ℕ → ℂ)) \ P

theorem nodes_off (P : Finset ℂ) (d b : ℕ) : ∀ z ∈ nodes P d b, z ∉ P := fun _ hz => (Finset.mem_sdiff.mp hz).2

theorem nodes_card (P : Finset ℂ) (d b : ℕ) : P.card + d + 2*b < (nodes P d b).card := by
  let S := (Finset.range (2*P.card+d+2*b+1)).image (Nat.cast : ℕ → ℂ)
  have hh : S ⊆ nodes P d b ∪ P := by
    intro z hz
    by_cases he : z ∈ P
    · exact Finset.mem_union_right _ he
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,he⟩)
  have hs : S.card = 2*P.card+d+2*b+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have he := (Finset.card_le_card hh).trans (Finset.card_union_le (nodes P d b) P)
  omega

theorem ComparisonBound.poly_iff {M : Numerators r} (h : ComparisonBound P (A none) b)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hm : Numerator P A M) (hd : BoundedBy M d) (σ : ArithmeticAut) :
    Iso P a A (act A σ) ↔ PolyTest P a M (mapPol σ ∘ M) b := by
  have hn := hm.acted hp σ
  refine ⟨?_,fun ht => ht.iso hm hn⟩
  rintro ⟨F,G,hf,hg,hk⟩
  obtain ⟨Q,hQ,he⟩ := h σ F hf.horizontal
  obtain ⟨R,hR,he'⟩ := h.reverse hp hg.horizontal hg.regular
  apply (poly_iff_nodes hm hn hd (fun j => map_degree σ (hd j)) (nodes_off P d b) (nodes_card P d b)).mpr
  have f := hf.congr (regular_polynomial Q) he
  have g := hg.congr (regular_polynomial R) he'
  refine ⟨Q,R,hQ,hR,fun t ht => ?_⟩
  have hz := nodes_off P d b t ht
  have hj := hk t hz
  rw [he t hz,he' t hz] at hj
  exact ⟨f.horizontal t hz,g.horizontal t hz,hj.1,hj.2,⟨f.filtered t hz,f.preserves t hz⟩,
    g.filtered t hz,g.preserves t hz⟩

end FilteredLine
end
end ZilberPink.Fuchsian
