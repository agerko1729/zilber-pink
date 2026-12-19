import ZilberPink.ABLRanks
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Common rank of polynomial functions on integral samples

For each degree the spans in characteristic zero have the
same rank, including the integral lattice of dyadic
polynomial functions. No finite sample size is needed.
-/

namespace ZilberPink.RationalLocus

open Set Module MvPolynomial
noncomputable section

variable {I J : Type} (x : J → I → ℤ) (d : ℕ) (R : Type) [CommRing R]

def samples : MvPolynomial I R →ₗ[R] (J → R) :=
  LinearMap.pi fun j => (aeval (Int.castRingHom R ∘ x j)).toLinearMap

def functions : Submodule R (J → R) := (restrictTotalDegree I R d).map (samples x R)

private def values (m : {a : I →₀ ℕ // a.sum (fun _ e => e) ≤ d}) : J → ℤ :=
  fun j => eval (x j) (monomial m.val 1)

private theorem samples_monomial (m : {a : I →₀ ℕ // a.sum (fun _ e => e) ≤ d}) :
    samples x R (monomial m.val 1) = liftValues R (values x d m) := by
  funext j
  change eval (Int.castRingHom R ∘ x j) (monomial m.val 1) = Int.castRingHom R (eval (x j) (monomial m.val 1))
  rw [eval₂_comp,← eval_map,map_monomial,map_one (Int.castRingHom R)]

private theorem functions_span : functions x d R = Submodule.span R (range (liftValues R ∘ values x d)) := by
  rw [functions,restrictTotalDegree,restrictSupport_eq_span,Submodule.map_span,image_image]
  congr 1
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨⟨s,hs⟩,(samples_monomial x d R ⟨s,hs⟩).symm⟩
  rintro ⟨s,rfl⟩
  exact ⟨s.val,s.property,samples_monomial x d R s⟩

private theorem integer_span : functions x d ℤ = Submodule.span ℤ (range (values x d)) := by
  rw [functions_span]
  have he : liftValues ℤ ∘ values x d = values x d := by
    funext i j
    exact Int.cast_id
  rw [he]

theorem finrank_functions [Finite I] [Nontrivial R] {K : Type} [Field K] [CharZero K]
    (F : R →+* K) (hi : Function.Injective F) :
    finrank R (functions x d R) = finrank ℤ (functions x d ℤ) := by
  letI : Module.Finite ℤ (Submodule.span ℤ (range (values x d))) := by
    rw [← integer_span]
    unfold functions
    infer_instance
  rw [functions_span,integer_span]
  exact finrank_liftValues R K F hi _

end
end ZilberPink.RationalLocus
