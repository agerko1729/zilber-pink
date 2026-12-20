import ZilberPink.GaugeLineCompare
import ZilberPink.GaugeLineTests

/-!
# Eliminating the gauge coefficients in each fixed format
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineTest GaugeDescent
variable {K : Type} {r : ℕ} (P : Finset ℂ) (a : Fin r → ℤ) (D : Format)

theorem witness_closed {A B : (K → ℂ) → Data r} {w : (K → ℂ) → Idx Bool r D.2 → ℂ}
    (ha : DataFamily A) (hb : DataFamily B) (hw : ∀ i, Expression (fun y => w y i)) :
    ClosedEquations (fun y => Witness P a (A y) (B y) D (w y)) := by
  let H (i) (y) := family P D.1 (w y) i
  let H' (i) (y) := jet P D.1 (w y) i
  have h₁ (i) : MatFamily (H i) := family_expression P D.1 hw i
  have h₂ (i) : MatFamily (H' i) := jet_expression P D.1 hw i
  have h₃ (i y) : Regular P (H i y) := family_regular P D.1 (w y) i
  have h₄ (i y z) (hz : z ∉ P) : HasDerivAt (H i y) (H' i y z) z :=
    family_derivative P D.1 (w y) i hz
  exact (arrow_closed a ha hb (h₁ true) (h₂ true) (h₃ true) (h₄ true)).both
    ((arrow_closed a hb ha (h₁ false) (h₂ false) (h₃ false) (h₄ false)).both
      (inverse_closed (h₁ true) (h₁ false)))

abbrev Coeffs (r n : ℕ) := Idx (Option (Fin r)) r n

variable (e : Option (Fin r) → ℕ) {n : ℕ}

theorem comparison_test (A : Data r) :
    Test {u : Coeffs r n → ℂ | ∃ w, Witness P a A (family P e u) D w} := by
  apply Test.for_some
  apply ClosedEquations.test
  refine witness_closed P a D (fun i z => MatExpr.const (A i z)) ?_ (fun i => Expression.proj (Sum.inr i))
  exact fun i z => family_expression P e (fun j => Expression.proj (Sum.inl j)) i z

def Compare (u v : Coeffs r n → ℂ) := Iso P a (family P e u) (family P e v)

theorem stratified_compare : Stratified (Compare P a e (n := n)) := by
  intro u
  obtain ⟨d,hd⟩ := exists_surjective_nat Format
  refine ⟨_,fun i => comparison_test P a (d i) e (family P e u),fun v => ?_⟩
  unfold Compare
  rw [iso_iff_witness]
  constructor
  · rintro ⟨D,w,h⟩
    obtain ⟨k,rfl⟩ := hd D
    exact ⟨k,w,h⟩
  rintro ⟨k,w,h⟩
  exact ⟨d k,w,h⟩

end FilteredLine
end
end ZilberPink.Fuchsian
