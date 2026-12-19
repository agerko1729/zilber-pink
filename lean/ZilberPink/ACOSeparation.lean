import Mathlib.Algebra.MvPolynomial.Funext
import ZilberPink.ACOReciprocal
import ZilberPink.ACOVertical

/-!
# A finite radial intersection criterion

An analytic hypersurface on a principal affine open lies in a
proper algebraic hypersurface if every line through one point of
its complement has finite intersection with it. No uniform bound
on the finite intersections is assumed.
-/

namespace ZilberPink.Coordinates

open Filter Set MvPolynomial
open scoped Topology

variable {d : ℕ} {S : Set (Vec d)} {p : MvPolynomial (Fin d) ℂ} {x : Vec d}

private theorem radial_specialization (P : MvPolynomial (Fin (d+1)) ℂ) (w : ℂ) (x : Vec d) :
    ∃ q : MvPolynomial (Fin d) ℂ, ∀ y, eval y q = Radial.value P (w • (y-x),w) := by
  let T : Fin (d+1) → MvPolynomial (Fin d) ℂ := Fin.cons (C w) (fun i => C w * (X i - C (x i)))
  refine ⟨bind₁ T P,fun y => ?_⟩
  change aeval y (bind₁ T P) = _
  rw [aeval_bind₁]
  have he : (fun i => aeval y (T i)) = Fin.cons w (w • (y-x)) := by
    ext i
    cases i using Fin.cases <;> simp [T]
  rw [he]
  rfl

theorem exists_poly_of_radial_finite (hs : ∀ y ∈ S, eval y p ≠ 0)
    (he : ∀ y, eval y p ≠ 0 → ∃ f : Vec d → ℂ, AnalyticAt ℂ f y ∧
      ∀ᶠ z in 𝓝 y, z ∈ S ↔ f z = 0)
    (hx : eval x p ≠ 0) (hn : x ∉ S)
    (hf : ∀ v : Vec d, {z : ℂ | x + z • v ∈ S}.Finite) :
    ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧ ∀ y ∈ S, eval y q = 0 := by
  obtain ⟨D,hD⟩ := Radial.exists_family hs he hx hn hf
  obtain ⟨P,hP,hz⟩ := hD.exists_polynomial
  have hn' : ∃ y : Vec (d+1), eval y (P * X 0) ≠ 0 := by
    by_contra! he
    exact (mul_ne_zero hP (X_ne_zero 0)) (MvPolynomial.funext (fun y => by rw [he,map_zero]))
  obtain ⟨v,hv⟩ := hn'
  rw [map_mul,eval_X,mul_ne_zero_iff] at hv
  obtain ⟨q,hq⟩ := radial_specialization P (v 0) x
  refine ⟨q,?_,fun y hy => ?_⟩
  · intro hh
    apply hv.1
    have h := hq (x + (v 0)⁻¹ • Fin.tail v)
    simpa [hh,Radial.value,smul_smul,hv.2] using h.symm
  rw [hq]
  apply hz
  refine ⟨hv.2,?_⟩
  simpa [Radial.point,smul_smul,hv.2] using hy

end ZilberPink.Coordinates
