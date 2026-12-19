import ZilberPink.RiemannMomentSymmetry

/-!
# Encoding the moments by coefficient polynomials in the base parameter
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

open Polynomial
abbrev Poly := Polynomial (Polynomial ℂ)

def table {R : Type} [CommRing R] (v : Rows d n R) (b : Entry n) : Polynomial R :=
  form (convertRows C v) b X

theorem eval_table (v : Rows d n ℂ) (b w) : (table v b).eval w = form v b w := by
  have h : convertRows (evalRingHom w) (convertRows C v) = v := by
    funext i j; exact eval_C
  change (evalRingHom w) (form (convertRows C v) b X) = _
  rw [map_form,h]
  exact congrArg _ eval_X

def generic (d : ℕ) (b : Entry n) := table (fun i j => MvPolynomial.X (i,j) :
  Rows d n (MvPolynomial (Fin d × Fin n) ℂ)) b

theorem insert_values (v : Rows d n ℂ) (b : Entry n) :
    (generic d b).map (MvPolynomial.eval (uncurry v)) = table v b := by
  let e := mapRingHom (MvPolynomial.eval (uncurry v))
  let a : Rows d n (MvPolynomial (Fin d × Fin n) ℂ) := fun i j => MvPolynomial.X (i,j)
  have h : convertRows e (convertRows C a) = convertRows C v := by
    funext i j
    change (C (MvPolynomial.X (i,j))).map (MvPolynomial.eval (uncurry v)) = C (v i j)
    simp
  change e (form (convertRows C a) b X) = _
  rw [map_form,h]
  exact congrArg _ (map_X _)

theorem coeff_perm (b : Entry n) (k : ℕ) (v : Rows d n ℂ) (e : Equiv.Perm (Fin d)) :
    MvPolynomial.eval (uncurry (v ∘ e)) ((generic d b).coeff k) =
    MvPolynomial.eval (uncurry v) ((generic d b).coeff k) := by
  rw [← coeff_map,← coeff_map,insert_values,insert_values]
  exact congrArg (fun p : Polynomial ℂ => p.coeff k) (form_perm (convertRows C v) b X e)

variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P} [T2Space Ω] (S : Sheets π)

theorem exists_moment {f : Ω → Fin n → ℂ} (h : ∀ i, S.Controlled (fun x => f x i)) (b : Entry n) :
    ∃ p : Poly, ∀ t, p.map (evalRingHom t.val) = table (f ∘ S.list t) b := by
  let H := generic S.degree b
  choose q hq using fun k => S.joint_polynomial h (H.coeff k) (coeff_perm b k)
  refine ⟨∑ k ∈ H.support, monomial k (q k),fun t => ?_⟩
  have he := insert_values (f ∘ S.list t) b
  conv at he => lhs; rw [(generic S.degree b).as_sum_support]
  simp only [Polynomial.map_sum,map_monomial] at he ⊢
  rw [← he]
  exact Finset.sum_congr rfl fun i _ => congrArg (monomial i) (hq i t)

end Moments

end
end ZilberPink.RiemannCover
