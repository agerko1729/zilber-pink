import ZilberPink.ComplexRational
import ZilberPink.LineApproxConjugates

/-!
# Transitivity over the Gaussian field

For an irreducible integer polynomial having a real
root, complex conjugation corrects the action on
the Gaussian unit without changing that root.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

theorem aut_embeddings {L : Type} [Field L] [NumberField L] (θ τ : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : L, σ (θ x) = τ x := by
  let K := algebraicClosure ℚ ℂ
  haveI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ K := ⟨⟩
  let u (f : L →+* ℂ) : L →+* K := {
    toFun := fun x => ⟨f x,mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom f.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic x))⟩
    map_zero' := Subtype.ext (map_zero f)
    map_one' := Subtype.ext (map_one f)
    map_add' := fun _ _ => Subtype.ext (map_add f _ _)
    map_mul' := fun _ _ => Subtype.ext (map_mul f _ _) }
  letI := (u θ).toAlgebra
  let v := (u τ).toRatAlgHom
  let g : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective (v.liftNormal K) (AlgHom.normal_bijective ℚ K K _)
  obtain ⟨σ,hσ⟩ := extend_to_complex g.toRingEquiv
  refine ⟨σ,fun x => ?_⟩
  have he : g (algebraMap L K x) = v x := v.liftNormal_commutes K x
  exact (hσ (algebraMap L K x)).trans (congrArg (algebraMap K ℂ) he)

variable {f : Polynomial ℤ} {x y : ℂ} (hf : Irreducible f) (hd : f.natDegree ≠ 0)

include hf hd in
private theorem aut_root (hx : (poly f).eval x = 0) (hy : (poly f).eval y = 0) :
    ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  let q := f.map (algebraMap ℤ ℚ)
  letI : Fact (Irreducible q) := ⟨(hf.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hf⟩
  have he : q.map (algebraMap ℚ ℂ) = poly f := by
    unfold q
    rw [Polynomial.map_map,Subsingleton.elim ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ)]
  rw [← he,eval_map] at hx hy
  obtain ⟨σ,hσ⟩ := aut_embeddings (AdjoinRoot.lift (algebraMap ℚ ℂ) x hx) (AdjoinRoot.lift (algebraMap ℚ ℂ) y hy)
  exact ⟨σ,by simpa only [AdjoinRoot.lift_root] using hσ (AdjoinRoot.root q)⟩

include hf hd in
theorem aut_root_gaussian {a : ℝ} (ha : (poly f).eval (a:ℂ) = 0) (hx : (poly f).eval x = 0) (hy : (poly f).eval y = 0) :
    ∃ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∧ σ x = y := by
  have h (z : ℂ) (hz : (poly f).eval z = 0) : ∃ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∧ σ (a:ℂ) = z := by
    obtain ⟨σ,hσ⟩ := aut_root hf hd ha hz
    have he : (σ Complex.I)^2 = Complex.I^2 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi|hi
    · exact ⟨σ,hi,hσ⟩
    refine ⟨(starRingAut (R:=ℂ)).trans σ,?_,?_⟩
    · change σ (star Complex.I) = Complex.I
      simp [hi]
    · change σ (star (a:ℂ)) = z
      simpa using hσ
  obtain ⟨σ,hσ,hs⟩ := h x hx
  obtain ⟨τ,hτ,ht⟩ := h y hy
  refine ⟨σ.symm.trans τ,?_,?_⟩
  · rw [RingEquiv.trans_apply,show σ.symm Complex.I = Complex.I from σ.symm_apply_eq.mpr hσ.symm,hτ]
  · rw [RingEquiv.trans_apply,← hs,σ.symm_apply_apply,ht]

end
end ZilberPink.Precision.LineApprox
