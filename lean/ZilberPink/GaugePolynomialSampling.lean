import ZilberPink.GaugePolynomialNodes
import ZilberPink.GaugePolynomialBounds

/-!
# Enough integer nodes remain after deleting all punctures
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
