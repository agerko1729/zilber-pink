import ZilberPink.AALDescent
import ZilberPink.AALDirection
import ZilberPink.AAGLine

/-!
# An arithmetic punctured line surjective on loop classes

The direction and the base value can both be taken over
the algebraic numbers. All deleted values are then algebraic.
-/

namespace ZilberPink.PathCover

open Coordinates PolynomialOpen PrimeChart.ArithmeticProjection Set Function Topology

noncomputable section

variable {d : ℕ}

namespace AffineSlice

variable {p : Poly d} (L : AffineSlice p)

def Arithmetic : Prop :=
  (∀ i, IsAlgebraic ℚ (L.offset i)) ∧ (∀ i, IsAlgebraic ℚ (L.velocity i)) ∧ Algebraic L.param

theorem vector_arithmetic (hL : L.Arithmetic) (σ : ArithmeticAut) (x : ℂ) :
    L.vector (σ x) = σ ∘ L.vector x := by
  ext i
  simp only [vector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,comp_apply,map_add,map_mul,
    σ.fix (hL.1 i),σ.fix (hL.2.1 i)]

theorem algebraic_punctures (hL : L.Arithmetic) (ha : Algebraic p) (z : ℂ) (hz : z ∈ L.P) :
    IsAlgebraic ℚ z := by
  have he : MvPolynomial.eval (L.vector z) p = 0 := not_not.mp fun hn => L.valid z hn hz
  apply algebraic_of_finite_orbit
  apply L.P.finite_toSet.subset
  rintro _ ⟨σ,rfl⟩
  by_contra hn
  let v : punctured L.P := ⟨σ z,hn⟩
  apply (L.inc v).property
  have h : (L.inc v).val = σ ∘ L.vector z := (L.formula v).trans (L.vector_arithmetic hL σ z)
  rw [h,eval_arithmetic σ _ ha,he,map_zero]

end AffineSlice

theorem exists_arithmetic_affineSlice {p : Poly (d+1)} (hp : p ≠ 0) :
    ∃ L : AffineSlice p, L.Arithmetic := by
  obtain ⟨v,hva,hv,hn⟩ := algebraic_direction hp
  obtain ⟨f,hm,he⟩ := monic_tilt_of p v hv hn
  let D := {u : Vec (d+1) | MvPolynomial.eval u p ≠ 0}
  have hd : IsOpen D := isOpen_ne_fun p.continuous_eval continuous_const
  let E : region f ≃ₜ D := (tilt v hv).subtype (fun t => (he t).symm)
  obtain ⟨c,hc⟩ := (show ∀ᶠ x in ComplexGerms.generic (0 : Vec d), x ∈ good f from generic_good hm 0).exists
  obtain ⟨a,ha,haa,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense c) _ (isOpen_interior.mem_nhds hc)
  let b := fiberPoint hm a
  let j : C(region f, D) := ⟨E,E.continuous⟩
  let i := j.comp (atFiber hm a)
  let t : Vec (d+1) := Fin.cons 0 a
  have ht (z : ℂ) : tilt v hv (Fin.cons z a) = t + z • v := by
    funext k
    cases k using Fin.cases <;> simp [tilt,t,mul_comm]
  have hform (z : punctured (roots f a)) : (i z).val = t + z.val • v := ht z.val
  let K : Poly (d+1) := MvPolynomial.X 0 * MvPolynomial.C (v 0)⁻¹
  have hvalid (z : ℂ) (hz : MvPolynomial.eval (t + z • v) p ≠ 0) : z ∉ roots f a := by
    rw [← ht] at hz
    exact (mem_region hm).mp ((he _).mp hz)
  have hinv (z : punctured (roots f a)) : MvPolynomial.eval (i z).val K = z.val := by
    unfold K
    rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    rw [hform z]
    simp [t,hv]
  have hl := (bijective_loops (hasBasis_of_isOpen (open_region f)) (hasBasis_of_isOpen hd) E
    (atFiber hm a b)).2
  let L : AffineSlice p := ⟨roots f a,b,t,v,K,i,hform,hvalid,hinv,surjective_comp hl (fiber_surjective hm ha)⟩
  refine ⟨L,?_,hva,?_⟩
  · intro j
    cases j using Fin.cases
    · exact isAlgebraic_zero
    · exact haa _
  let w : algebraicClosure ℚ ℂ := ⟨v 0,mem_algebraicClosure_iff.mpr (hva 0)⟩
  let q : MvPolynomial (Fin (d+1)) (algebraicClosure ℚ ℂ) := MvPolynomial.X 0 * MvPolynomial.C w⁻¹
  have hq : q.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = K := by
    simp only [q,map_mul,MvPolynomial.map_X,MvPolynomial.map_C,map_inv₀]
    rfl
  change Algebraic K
  rw [← hq]
  exact Chow.algebraic_map q

end
end ZilberPink.PathCover
