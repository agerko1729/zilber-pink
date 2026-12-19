import ZilberPink.ConductorModel
import ZilberPink.CycloPencil

/-!
# Height estimates at a prime cyclotomic specialization
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation
open CycloSpecialization (join parameter specialize pencil equation)

namespace Pencil

variable {E : CoeffField} [NumberField E] {m N : ℕ} {t : ℂ} {r D : ℝ}
    (P : Pencil E m N t r (Real.exp D)) {p : ℕ} {ζ : ℂ}

omit [NumberField E] in
theorem integral_equation (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p) :
    ∃ f : Polynomial (𝓞 (join E ζ)), embed f = specialize (pencil P.num P.den) ζ ∧
      Measures f (Real.exp (N*(17*D))) := by
  let K := join E ζ
  let ι := (IntermediateField.inclusion (show E ≤ K from le_sup_left)).toRingHom
  let φ := NumberField.RingOfIntegers.mapRingHom ι
  let z : K := parameter E ζ
  have hi : IsIntegral ℤ z := (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp (hζ.isIntegral hp.pos)
  let y : 𝓞 K := ⟨z,hi⟩
  let f := P.Q.map φ-C y*P.R.map (Int.castRingHom (𝓞 K))
  have he (σ : K →+* ℂ) : f.map (coeffMap σ) = P.Q.map (coeffMap (σ.comp ι))-C (σ z)*poly P.R := by
    unfold f
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,Polynomial.map_map,
      Subsingleton.elim ((coeffMap σ).comp (Int.castRingHom (𝓞 K))) (Int.castRingHom ℂ)]
    rfl
  refine ⟨f,?_,fun σ => ?_⟩
  · apply Polynomial.map_injective _ (algebraMap K ℂ).injective
    rw [CycloSpecialization.view_specialize,CycloSpecialization.at_pencil,P.equation_eq,
      Plane.view_embed,embed,Polynomial.map_map]
    exact he _
  have hz : z^p = 1 := Subtype.ext hζ.pow_eq_one
  have hnorm : ‖σ z‖ ≤ 1 := (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hz,map_one]) hp.ne_zero).le
  rw [he σ]
  apply (P.measures _ _ hnorm).trans_eq
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  ring

theorem cost (hg : Gaussian.field ≤ E) (hD : 0 < D) (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
    (hi : Irreducible (specialize (pencil P.num P.den) ζ)) {x : ℂ} (hx : (equation P.num P.den ζ).eval x = 0) :
    ∃ h : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => x) (Module.finrank ℚ (join E ζ)*(m*N)) h ∧
      (m:ℝ)*(1+h) ≤ 2*(m+17*D) := by
  let K := join E ζ
  letI := CycloSpecialization.join_finite (E:=E) hp hζ
  obtain ⟨f,he,hf⟩ := P.integral_equation hp hζ
  have hd := CycloSpecialization.equation_degree (P.monic.map (algebraMap (𝓞 E) E)) P.den_degree ζ
  have hv : view (embed f) = equation P.num P.den ζ := by
    rw [he,view,CycloSpecialization.view_specialize,CycloSpecialization.at_pencil]
  have hφ : Function.Injective (Plane.base K) := (algebraMap K ℂ).injective.comp Subtype.val_injective
  have hh : f.map (Plane.base K) = equation P.num P.den ζ := (Plane.view_embed f).symm.trans hv
  have hm : f.Monic := by
    apply hφ
    rw [← leadingCoeff_map_of_injective hφ,map_one,hh]
    exact hd.monic
  have hdeg : f.natDegree = m*N := by
    rw [← hm.natDegree_map (Plane.base K),hh]
    exact hd.natDegree_eq.trans P.num_degree
  have hd' : 0 < m*N := Nat.zero_le _ |>.trans_lt P.low
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; simp at hd'))
  obtain ⟨h,hcost,hbound⟩ := arithmeticCost_root (hg.trans (show E ≤ K from le_sup_left)) hm (by rwa [he])
    (by rwa [hdeg]) (by positivity) hf (show (view (embed f)).eval x = 0 by rwa [hv])
  rw [hdeg] at hcost hbound
  refine ⟨h,hcost,(mul_le_mul_iff_right₀ hn).mp ?_⟩
  rw [Nat.cast_mul] at hbound
  linarith only [hbound]

end Pencil

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
