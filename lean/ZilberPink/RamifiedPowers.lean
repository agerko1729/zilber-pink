import ZilberPink.RamifiedPlane

/-!
# Examples with a simple totally ramified point

The fibers are given by the equation
`y^d = x * q(x)`. This includes the cubic
`y² = x³ - x` at every prime.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {R S : Type} [CommRing R] [CommRing S]

def radical (q : Polynomial R) (d : ℕ) : Polynomial (Polynomial R) :=
  C (X^d) - (X*q).map C

theorem radical_fiber (q : Polynomial R) (d : ℕ) (φ : R →+* S) (x : S) :
    fiber φ (radical q d) x = X^d - C (x*(q.map φ).eval x) := by
  simp only [fiber,radical,eval₂_sub,eval₂_C,coe_mapRingHom,Polynomial.map_pow,Polynomial.map_X]
  rw [← eval_map,Polynomial.map_map,mapRingHom_comp_C,← Polynomial.map_map,eval_map,eval₂_at_apply,
    Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X]

variable {E : CoeffField} {P : Ideal (𝓞 E)} {q : Polynomial (𝓞 E)} {d : ℕ}

theorem ramification_radical (hd : 0 < d) (hq : q.coeff 0 ∉ P) : Ramification P (radical q d) d := by
  refine ⟨hd,fun x => ?_,?_,?_⟩
  · rw [radical_fiber]
    have hl (y : ℂ) : (C y).natDegree < (X^d : Polynomial ℂ).natDegree := by rwa [natDegree_C,natDegree_X_pow]
    exact ⟨(monic_X_pow d).sub_of_left (degree_lt_degree (hl _)),
      (natDegree_sub_eq_left_of_natDegree_lt (hl _)).trans (natDegree_X_pow _)⟩
  · simp [radical,coeff_zero_eq_eval_zero]
  · refine ⟨-q,?_,by simpa using hq⟩
    have he : (evalRingHom (0:𝓞 E)).comp C = RingHom.id _ := by ext; simp
    simp only [radical,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,he,Polynomial.map_id,
      coe_evalRingHom,eval_pow,eval_X,zero_pow hd.ne',C_0,zero_sub,mul_neg]

theorem ramification_cubic (hP : P.IsPrime) : Ramification P (radical (X^2-1) 2) 2 := by
  letI := hP
  apply ramification_radical (by decide)
  simpa [coeff_zero_eq_eval_zero] using P.one_notMem

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
