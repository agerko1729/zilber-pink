import ZilberPink.QPHeight
import ZilberPink.NumberFieldPolynomial
import ZilberPink.TupleSpecialization
import ZilberPink.DefinedOverAlgebraics

/-!
# Separated parameters are generic over the algebraic numbers
-/

namespace ZilberPink.Separation

open Filter MvPolynomial

variable {d : ℕ} {S : Set (Fin d → ℂ)} {x y : Fin d → ℂ} {p : MvPolynomial (Fin d) ℂ}

theorem eventually_mem_affineTests (hp : ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    ∀ᶠ k in atTop, p ∈ affineTests d k := by
  obtain ⟨K,hK,hF,σ,q,hq⟩ := Chow.exists_numberField_polynomial hp
  letI := hK
  letI := hF
  obtain ⟨a,ha⟩ := exists_nat_gt (Height.logHeight (affineTuple q))
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop q.totalDegree,eventually_ge_atTop (Module.finrank ℚ K)]
    with k hk hd hb
  refine ⟨K,hK,hF,σ,q,hd,hb,?_,hq.symm⟩
  have hn : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have ht : (a : ℝ) ≤ k := by exact_mod_cast hk
  exact (ha.le.trans ht).trans (le_mul_of_one_le_right (by positivity) hn)

theorem SeparatedOn.eq_zero_iff (hx : SeparatedOn S x) (hp : ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    eval x p = 0 ↔ ∀ y ∈ S, eval y p = 0 := by
  obtain ⟨hS,c,hc⟩ := hx
  refine ⟨fun h y hy => ?_,fun h => h x hS⟩
  by_contra hn
  obtain ⟨k,hk,hp'⟩ := (hc.and (eventually_mem_affineTests hp)).exists
  have ht := (Real.exp_pos _).trans_le (hk p hp' ⟨y,hy,hn⟩)
  rw [h, norm_zero] at ht
  exact lt_irrefl _ ht

theorem SeparatedOn.specializes (hx : SeparatedOn S x) (hy : y ∈ S) :
    Specialization.Specializes x y := by
  intro f he
  rw [eval₂_eq_eval_map] at he ⊢
  exact (hx.eq_zero_iff (Chow.algebraic_map f)).mp he y hy

end ZilberPink.Separation
