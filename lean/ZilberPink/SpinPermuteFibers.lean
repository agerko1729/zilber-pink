import ZilberPink.SpinSliceCone
import ZilberPink.AALLine

/-! A punctured line carrying the ambient fundamental group, with prescribed transverse parameters. -/

namespace ZilberPink.PathCover.SpinSlice

open Coordinates PolynomialOpen AffinePrincipal Separation.Nilpotence Function Filter Set Module
open scoped Topology
noncomputable section

variable {d : ℕ} {p : Poly (d+1)}

open PrimeChart.ArithmeticProjection

-- The construction of AALLine with the direction fixed in advance and a neighborhood condition on the intercept.
theorem affine_slice_near {v : Vec (d+1)} (hva : ∀ i, IsAlgebraic ℚ (v i)) (hv : v 0 ≠ 0)
    (hn : (Separation.Nilpotence.along v p).coeff p.totalDegree ≠ 0) {y : Vec d} {Y : Vec d → Prop} (hY : ∀ᶠ x in 𝓝 y, Y x) :
    ∃ (a : Vec d) (L : AffineSlice p), Y a ∧ L.offset = Fin.cons 0 a ∧ L.velocity = v ∧ L.Arithmetic := by
  obtain ⟨f,hm,he⟩ := monic_tilt_of p v hv hn
  let D := {u : Vec (d+1) | MvPolynomial.eval u p ≠ 0}
  have hd : IsOpen D := isOpen_ne_fun p.continuous_eval continuous_const
  let E : PolynomialOpen.region f ≃ₜ D := (tilt v hv).subtype (fun t => (he t).symm)
  obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ x in ComplexGerms.generic y, x ∈ good f from generic_good hm y).and
    (ComplexGerms.generic_le_nhds hY.eventually_nhds)).exists
  obtain ⟨a,⟨ha,hay⟩,haa,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense c) _
    (inter_mem (isOpen_interior.mem_nhds hc) hc')
  let b := fiberPoint hm a
  let j : C(PolynomialOpen.region f, D) := ⟨E,E.continuous⟩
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
  refine ⟨a,L,hay,rfl,rfl,?_,hva,?_⟩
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
end ZilberPink.PathCover.SpinSlice
