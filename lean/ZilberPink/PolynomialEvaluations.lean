import ZilberPink.TannakianFinite
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic

/-!
# Finite witnesses for a bounded-degree polynomial identity
-/

namespace ZilberPink.Coordinates

open Function Set Filter
noncomputable section

open MvPolynomial
variable {X : Type} {d : ℕ} (f : X → Fin d → ℂ)

/-- The witnesses depend on the set and the degree, but work
simultaneously for arbitrary complex coefficients. -/
theorem finite_degree_witnesses (D : ℕ) (S : Set X) :
    ∃ T : Finset X, ↑T ⊆ S ∧ ∀ q : MvPolynomial (Fin d) ℂ, q.totalDegree ≤ D →
      (∀ x ∈ T, eval (f x) q = 0) → ∀ x ∈ S, eval (f x) q = 0 := by
  classical
  let L : MvPolynomial (Fin d) ℂ →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi fun x : S => (aeval (f x.val)).toLinearMap
  have he (q) (x : S) : L q x = eval (f x.val) q := by
    change aeval (f x.val) q = _
    rw [aeval_eq_eval]
  let U := restrictTotalDegree (Fin d) ℂ D
  have hu : U.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨T,hT⟩ := Tannakian.finite_evaluations (U.map L) (hu.map L)
  refine ⟨T.image Subtype.val,?_,fun q hq hh x hx => ?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  have ht : L q ∈ U.map L := ⟨q,(mem_restrictTotalDegree _ _ _).mpr hq,rfl⟩
  have hz : L q = 0 := hT _ ht _ (Submodule.zero_mem _) (fun z h =>
    (he q z).trans (hh z (Finset.mem_image_of_mem _ h)))
  exact (he q ⟨x,hx⟩).symm.trans (congrFun hz ⟨x,hx⟩)

end
end ZilberPink.Coordinates
