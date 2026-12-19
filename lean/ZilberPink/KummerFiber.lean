import ZilberPink.KummerEisenstein
import ZilberPink.KummerConjugates
import ZilberPink.KummerRounding
import Mathlib.Analysis.Polynomial.Basic

/-!
# A single orbit throughout a polynomial fiber

A negative constant term ensures that the
composition still has a real root. Hence every
lift of the chosen root lies in one orbit fixing
the projected value and the Gaussian unit.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter

theorem exists_real_root {f : Polynomial ℤ} (hf : f.Monic) (hd : 0 < f.natDegree) (hc : f.eval 0 < 0) :
    ∃ a : ℝ, (poly f).eval (a:ℂ) = 0 := by
  let p := realPoly f
  have hm : p.Monic := hf.map _
  have hd' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp ((realPoly_degree f).symm ▸ hd)
  have h₀ : p.eval 0 ≤ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    unfold p realPoly
    rw [coeff_map,coeff_zero_eq_eval_zero]
    exact Int.cast_nonpos.mpr hc.le
  obtain ⟨b,hb⟩ := ((p.tendsto_atTop_of_leadingCoeff_nonneg hd' (by rw [hm.leadingCoeff]; norm_num)).eventually
    (eventually_ge_atTop 0)).exists
  obtain ⟨a,ha⟩ := intermediate_value_univ 0 b p.continuous ⟨h₀,hb⟩
  refine ⟨a,?_⟩
  change (poly f).eval (algebraMap ℝ ℂ a) = 0
  rw [← realPoly_map,eval_map,eval₂_at_apply]
  exact (congrArg (algebraMap ℝ ℂ) ha).trans (map_zero _)

theorem cover_fiber {m : ℕ} {q p : Polynomial ℤ} (hq : q.natDegree < m)
    (hc : (perturbed m q).eval 0 < 0) (hp : ramified p) {z x y : ℂ}
    (hz : (poly (perturbed m q)).eval z = 0) (hx : (poly p).eval x = z) (hy : (poly p).eval y = z) :
    ∃ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∧ σ z = z ∧ σ x = y := by
  let f := (perturbed m q).comp p
  have hf : f.Monic := (perturbed_monic hq).comp hp.1 hp.2.1.ne'
  have hd : 0 < f.natDegree := by
    unfold f
    rw [natDegree_comp,perturbed_degree hq]
    exact Nat.mul_pos (by omega) hp.2.1
  obtain ⟨a,ha⟩ := exists_real_root hf hd (by simpa only [f,eval_comp,hp.2.2.1] using hc)
  have he (x : ℂ) (hx : (poly p).eval x = z) : (poly f).eval x = 0 := by
    unfold poly f
    rw [map_comp,eval_comp,hx]
    exact hz
  obtain ⟨σ,hσ,hxy⟩ := aut_root_gaussian (perturbed_irreducible hq hp) hd.ne' ha (he x hx) (he y hy)
  refine ⟨σ,hσ,?_,hxy⟩
  let τ := σ.toRingHom
  have hτ : (poly p).map τ = poly p := by
    unfold poly
    rw [Polynomial.map_map,Subsingleton.elim (τ.comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
  change τ z = z
  conv_lhs => rw [← hx,← eval₂_at_apply,← eval_map,hτ,show τ x = y from hxy,hy]

end
end ZilberPink.Precision.LineApprox
