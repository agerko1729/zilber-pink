import ZilberPink.AABLine
import ZilberPink.AAGRestriction

/-!
# An affine line in the polynomial open

The loop homomorphism is induced by the specified inclusion.
The parameter is a polynomial in the ambient coordinates.
-/

namespace ZilberPink.PathCover

open Coordinates PolynomialOpen Set Function Topology

noncomputable section

variable {d : ℕ}

structure AffineSlice (p : Poly d) where
  P : Finset ℂ
  w : punctured P
  offset : Vec d
  velocity : Vec d
  param : Poly d
  inc : C(punctured P, {u : Vec d // MvPolynomial.eval u p ≠ 0})
  formula : ∀ z, (inc z).val = offset + z.val • velocity
  valid : ∀ z : ℂ, MvPolynomial.eval (offset + z • velocity) p ≠ 0 → z ∉ P
  inverse : ∀ z, MvPolynomial.eval (inc z).val param = z.val
  loops : Surjective (FundamentalGroup.map inc w)

namespace AffineSlice

variable {p : Poly d} (L : AffineSlice p)

def vector (z : ℂ) : Vec d := L.offset + z • L.velocity

theorem analytic_vector (z : ℂ) : AnalyticAt ℂ L.vector z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem embedding : IsEmbedding L.inc := by
  let q := fun u : {u : Vec d // MvPolynomial.eval u p ≠ 0} => MvPolynomial.eval u.val L.param
  have he : q ∘ L.inc = Subtype.val := funext L.inverse
  exact IsEmbedding.of_comp L.inc.continuous (L.param.continuous_eval.comp continuous_subtype_val)
    (show IsEmbedding (q ∘ L.inc) by rw [he]; exact IsEmbedding.subtypeVal)

end AffineSlice

theorem exists_affineSlice {p : Poly (d+1)} (hp : p ≠ 0) : Nonempty (AffineSlice p) := by
  obtain ⟨v,hv,f,hm,he⟩ := monic_tilt hp
  let D := {u : Vec (d+1) | MvPolynomial.eval u p ≠ 0}
  have hd : IsOpen D := isOpen_ne_fun p.continuous_eval continuous_const
  let E : region f ≃ₜ D := (tilt v hv).subtype (fun t => (he t).symm)
  obtain ⟨a,ha⟩ := (show ∀ᶠ x in ComplexGerms.generic (0 : Vec d), x ∈ good f from generic_good hm 0).exists
  let b := fiberPoint hm a
  let j : C(region f, D) := ⟨E,E.continuous⟩
  let i := j.comp (atFiber hm a)
  let t : Vec (d+1) := Fin.cons 0 a
  have ht (z : ℂ) : tilt v hv (Fin.cons z a) = t + z • v := by
    funext k
    cases k using Fin.cases <;> simp [tilt,t,mul_comm]
  have hform (z : punctured (roots f a)) : (i z).val = t + z.val • v := ht z.val
  refine ⟨⟨roots f a,b,t,v,MvPolynomial.X 0 * MvPolynomial.C (v 0)⁻¹,i,hform,?_,?_,?_⟩⟩
  · intro z hz
    rw [← ht] at hz
    exact (mem_region hm).mp ((he _).mp hz)
  · intro z
    rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    change (i z).val 0 * (v 0)⁻¹ = z.val
    rw [hform z]
    simp [t,hv]
  have hl := (bijective_loops (hasBasis_of_isOpen (open_region f)) (hasBasis_of_isOpen hd) E
    (atFiber hm a b)).2
  exact surjective_comp hl (fiber_surjective hm ha)

end
end ZilberPink.PathCover
