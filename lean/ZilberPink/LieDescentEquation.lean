import ZilberPink.LieDescentScalar
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Regular horizontal maps and arithmetic conjugation

In fixed frames, conjugation preserves the Hom equation
when the two connection matrices transform entrywise.
-/

namespace ZilberPink.Fuchsian

open Coordinates Filter
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ} {A B F : ℂ → Mat r}

def Equivariant (P : Finset ℂ) (A : ℂ → Mat r) : Prop :=
  ∀ (σ : ArithmeticAut) z, z ∉ P → A (σ z) = σ.toRingHom.mapMatrix (A z)

def ArithmeticRegular {s : ℕ} (P : Finset ℂ) (F : ℂ → Matrix (Fin s) (Fin r) ℂ) : Prop :=
  ∃ (N : ℕ) (q : Matrix (Fin s) (Fin r) (Polynomial ℂ)), (∀ i j k, IsAlgebraic ℚ ((q i j).coeff k)) ∧
    ∀ z ∉ P, ∀ i j, F z i j = (q i j).eval z / poles P z ^ N

theorem ArithmeticRegular.equivariant (h : ArithmeticRegular P F) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    Equivariant P F := by
  obtain ⟨N,q,hq,he⟩ := h
  intro σ z hz
  ext i j
  have hh : (q i j).map σ.toRingHom = q i j := by
    ext k
    rw [Polynomial.coeff_map]
    exact σ.fix (hq i j k)
  have hv : (q i j).eval (σ z) = σ ((q i j).eval z) := by
    have ht := Polynomial.eval_map_apply (p := q i j) σ.toRingHom z
    rw [hh] at ht
    exact ht
  change F (σ z) i j = σ (F z i j)
  rw [he _ (off_arithmetic hp σ hz),he z hz,map_div₀,map_pow,arithmetic_poles hp,hv]

theorem Regular.arithmetic (h : Regular P F) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (he : Equivariant P F) :
    ArithmeticRegular P F := by
  obtain ⟨N,q,hq⟩ := h
  refine ⟨N,q,fun i j => algebraic_coefficients_of_equivariant hp ?_,hq⟩
  intro σ z hz
  have hh (t) (ht : t ∉ P) : (q i j).eval t = F t i j * poles P t ^ N :=
    ((eq_div_iff (pow_ne_zero N ((poles_ne_zero _ _).mpr ht))).mp (hq t ht i j)).symm
  rw [hh _ (off_arithmetic hp σ hz),hh _ hz,map_mul,map_pow,arithmetic_poles hp,he σ z hz]
  rfl

noncomputable def conjugate (σ : ArithmeticAut) (F : ℂ → Mat r) (z : ℂ) : Mat r :=
  σ.toRingHom.mapMatrix (F (σ.symm z))

theorem conjugate_apply (σ : ArithmeticAut) (F : ℂ → Mat r) (z : ℂ) :
    conjugate σ F (σ z) = σ.toRingHom.mapMatrix (F z) := by rw [conjugate,σ.symm_apply_apply]

theorem Regular.conjugate_deriv (h : Regular P F) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) {z : ℂ} {M : Mat r} (hz : z ∉ P) (hd : HasDerivAt F M z) :
    HasDerivAt (conjugate σ F) (σ.toRingHom.mapMatrix M) (σ z) := by
  obtain ⟨N,q,hq⟩ := h
  let b := polePolynomial P ^ N
  have he (x : ℂ) : b.eval x = poles P x ^ N := by simp only [b,Polynomial.eval_pow,eval_polePolynomial]
  have hb : b.eval z ≠ 0 := by rw [he]; exact pow_ne_zero _ ((poles_ne_zero P z).mpr hz)
  let L : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v i j => v (i,j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hh : HasDerivAt (fun t (ij : Fin r × Fin r) => conjugate σ F t ij.1 ij.2)
      (fun ij => σ (M ij.1 ij.2)) (σ z) := by
    apply hasDerivAt_pi.mpr
    rintro ⟨i,j⟩
    let e : Mat r →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j
    have ha (t) (ht : t ∉ P) : F t i j = (q i j).eval t / b.eval t := by rw [he,hq t ht]
    exact conjugate_derivative hp σ (f := fun t => F t i j) ha hz hb
      (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hd)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hh

theorem Horizontal.conjugate_equation (h : Horizontal P A B F) (hf : Regular P F)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : Equivariant P A) (hb : Equivariant P B) (σ : ArithmeticAut) :
    Horizontal P A B (conjugate σ F) := by
  intro t ht
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := by simpa using off_arithmetic hp σ.symm ht
  rw [ha σ z hz,hb σ z hz,conjugate_apply,← map_mul,← map_mul,← map_sub]
  exact hf.conjugate_deriv hp σ hz (h z hz)

end ZilberPink.Fuchsian
