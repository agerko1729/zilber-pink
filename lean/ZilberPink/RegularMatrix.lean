import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import ZilberPink.ImplicitDerivative

/-!
# Matrix operations on regular germs

The determinant and the adjugate are polynomial in the entries.
On the invertible locus, the same arithmetic regularity therefore
holds for the entries of the inverse.
-/

namespace ZilberPink.Coordinates.RegularOverAlgebraics

open Filter MvPolynomial
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

variable {d m r : ℕ} {g : Vec d → Vec m} {A B : Vec d → Mat r}

/-- Inverting a nonvanishing germ exchanges its numerator and denominator. -/
theorem inv {f : Vec d → ℂ} (hf : RegularOverAlgebraics g f)
    (hg : ContinuousAt g 0) (h₀ : f 0 ≠ 0) :
    RegularOverAlgebraics g (fun t => (f t)⁻¹) := by
  obtain ⟨p, q, h⟩ := hf
  have hp : eval₂ ι (g 0) p ≠ 0 := by
    intro hz
    exact h₀ (by rw [h.self_of_nhds.2, hz, zero_div])
  apply of_ratio hg (p := q) hp
  filter_upwards [h] with t ht
  rw [ht.2, inv_div]

theorem matrix_mul (hA : ∀ i j, RegularOverAlgebraics g (fun t => A t i j))
    (hB : ∀ i j, RegularOverAlgebraics g (fun t => B t i j)) (i j : Fin r) :
    RegularOverAlgebraics g (fun t => (A t * B t) i j) :=
  sum Finset.univ fun k => (hA i k).mul (hB k j)

theorem matrix_det (hA : ∀ i j, RegularOverAlgebraics g (fun t => A t i j)) :
    RegularOverAlgebraics g (fun t => (A t).det) := by
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) K
  let u := fun (t : Vec d) (ij : Fin r × Fin r) => A t ij.1 ij.2
  have hu (ij : Fin r × Fin r) : RegularOverAlgebraics g (fun t => u t ij) := hA _ _
  apply (eval_regular hu X.det).congr
  refine Eventually.of_forall fun t => ?_
  let e := eval₂Hom ι (u t)
  have he : e.mapMatrix X = A t := Matrix.mvPolynomialX_map_eval₂ ι (A t)
  exact (e.map_det X).trans (congrArg Matrix.det he)

theorem matrix_adjugate (hA : ∀ i j, RegularOverAlgebraics g (fun t => A t i j))
    (i j : Fin r) :
    RegularOverAlgebraics g (fun t => (A t).adjugate i j) := by
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) K
  let u := fun (t : Vec d) (ij : Fin r × Fin r) => A t ij.1 ij.2
  have hu (ij : Fin r × Fin r) : RegularOverAlgebraics g (fun t => u t ij) := hA _ _
  apply (eval_regular hu (X.adjugate i j)).congr
  refine Eventually.of_forall fun t => ?_
  let e := eval₂Hom ι (u t)
  have he : e.mapMatrix X = A t := Matrix.mvPolynomialX_map_eval₂ ι (A t)
  have ha : e.mapMatrix X.adjugate = (A t).adjugate := by rw [e.map_adjugate, he]
  exact congrArg (fun M : Mat r => M i j) ha

theorem matrix_inv (hA : ∀ i j, RegularOverAlgebraics g (fun t => A t i j))
    (hg : ContinuousAt g 0) (hd : (A 0).det ≠ 0) (i j : Fin r) :
    RegularOverAlgebraics g (fun t => (A t)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((matrix_det hA).inv hg hd).mul (matrix_adjugate hA i j)

end ZilberPink.Coordinates.RegularOverAlgebraics
