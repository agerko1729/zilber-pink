import ZilberPink.PolynomialExtension
import ZilberPink.RootProductBound
import ZilberPink.SelectedRoots

/-!
# Polynomiality of the root product over a separated piece

The product over distinct values of one function on the chosen
piece is analytic of polynomial growth over a principal open.
It is therefore polynomial there. Substitution yields an element
of the original coordinate algebra.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]
    [IsScalarTower ℂ (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]
    [Algebra.IsIntegral (Pol d) (Coord P)]

theorem exists_selected_polynomial {U V : Set (Vec n)} (hu : IsOpen U) (hv : IsOpen V)
    (q : Pol n) {p : Pol d}
    (hc : ∀ t, MvPolynomial.eval t p ≠ 0 → ∀ g : Coord P →ₐ[ℂ] ℂ, Above g t →
      (g ∘ coords P ∈ U ↔ g ∘ coords P ∉ V))
    (hs : ∀ t z, MvPolynomial.eval t p ≠ 0 → z ∈ selectedRoots P V q t →
      (minpoly (Pol d) (coordMap P q)).derivative.eval₂ (MvPolynomial.eval t) z ≠ 0) :
    ∃ b : Coord P, ∀ t, MvPolynomial.eval t p ≠ 0 → ∀ g : Coord P →ₐ[ℂ] ℂ, Above g t →
      (g b = 0 ↔ g (coordMap P q) ∈ selectedRoots P V q t) := by
  let L : Vec d → Finset ℂ := selectedRoots P V q
  let f := minpoly (Pol d) (coordMap P q)
  have hm : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (coordMap P q))
  have hr : ∀ t z, z ∈ L t → f.eval₂ (MvPolynomial.eval t) z = 0 := selectedRoots_root P V q
  let a : Pol (d + 1) := MvPolynomial.rename Fin.succ p
  have he (u : Vec (d + 1)) : MvPolynomial.eval u a = MvPolynomial.eval (Fin.tail u) p :=
    MvPolynomial.eval_rename _ _ _
  have ha (u : Vec (d + 1)) (h : MvPolynomial.eval u a ≠ 0) : AnalyticAt ℂ (rootProduct L) u := by
    rw [he] at h
    have hh := (p.continuous_eval.continuousAt.eventually_ne h).mono (fun t ht => hc t ht)
    exact analyticAt_rootProduct hr (fun z hz => hs _ z h hz)
      (selectedRoots_lower P hu q _ hh) (selectedRoots_upper P hv q _)
  obtain ⟨C, _, N, hbound⟩ := rootProduct_bound hm hr
  obtain ⟨r, hr⟩ := exists_polynomial_of_growth ha (fun x _ => hbound x)
  let b : Fin (d + 1) → Coord P := Fin.cons (coordMap P q) (algebraMap (Pol d) (Coord P) ∘ MvPolynomial.X)
  refine ⟨MvPolynomial.aeval b r, fun t ht g hg => ?_⟩
  have ht' : Fin.tail (g ∘ b) = t := by
    funext j
    change g (algebraMap (Pol d) (Coord P) (MvPolynomial.X j)) = t j
    rw [hg, MvPolynomial.eval_X]
  have h := hr (g ∘ b) (by rwa [he, ht'])
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  change MvPolynomial.eval (g ∘ b) r = 0 ↔ _
  rw [← h, rootProduct, ht']
  simp [b, L, Finset.prod_eq_zero_iff, sub_eq_zero]

end ZilberPink.PrimeChart
