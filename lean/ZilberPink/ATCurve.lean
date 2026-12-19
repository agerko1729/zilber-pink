import ZilberPink.FrameClosure
import ZilberPink.ATEntries
import ZilberPink.MLSpan
import ZilberPink.LieNormalizer

/-!
# Holomorphic arc tangents satisfy the polynomial tests
-/

namespace ZilberPink.Arithmetic

open Coordinates Filter MvPolynomial
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ}

theorem eval_hasDerivAt {I : Type*} [Fintype I] (p : MvPolynomial I ℂ) {f : ℂ → I → ℂ}
    {v : I → ℂ} {z : ℂ} (h : ∀ i, HasDerivAt (fun t => f t i) (v i) z) :
    HasDerivAt (fun t => eval (f t) p) (diffTest p (f z) v) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, diffTest_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, diffTest_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, diffTest_mul, diffTest_X]
    exact hp.mul (h i)

theorem tangent_of_mem_lie {S : Set (Mat r)} {X : Mat r} (hx : X ∈ lie (frameClosure S)) :
    Tangent ℂ S X := by
  obtain ⟨f, h0, hf, hd⟩ := hx
  apply tangent_iff_entries.mpr
  intro p hp
  have he : (fun t => eval (entries (f t)) p) =ᶠ[𝓝 0] fun _ => 0 := hf.mono fun _ ht =>
    MatrixWords.mem_affine_iff_inClosure.mp ht.2 _ entry p hp
  have ht (i : Fin (r*r)) : HasDerivAt (fun t => entries (f t) i) (entries X i) 0 := by
    unfold entries
    rw [← (hd _ _).2]
    exact (hd _ _).1.differentiableAt.hasDerivAt
  have hh := (eval_hasDerivAt (f := fun t => entries (f t)) p ht).deriv
  rwa [h0, he.deriv_eq, deriv_const, eq_comm] at hh

end ZilberPink.Arithmetic
