import ZilberPink.ParameterProjective
import ZilberPink.QTTest

/-!
# Bounding the height of an array using a common denominator
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open NumberField Separation
open scoped NumberField
namespace Equation
variable {ι : Type} [Finite ι] {L : CoeffField} [NumberField L] {D H N : ℕ}

private theorem tuple_integral {x : ι → L} (hi : ∀ i, IsIntegral ℤ (x i))
    (hb : ∀ i (σ : L →+* ℂ), ‖σ (x i)‖ ≤ (2:ℝ)^H) :
    Height.mulHeight x ≤ (2:ℝ)^(H * Module.finrank ℚ L) := by
  let y : Option ι → L := fun t => t.elim 1 x
  have hy : y ≠ 0 := fun he => one_ne_zero (congrFun he none)
  have hf (v : FinitePlace L) : (⨆ j, v (y j)) = 1 := by
    have hv : ∀ j, v (y j) ≤ 1 := by
      rintro (_|i)
      · change v 1 ≤ 1
        simp
      change v (x i) ≤ 1
      rw [← v.norm_embedding_eq]
      exact FinitePlace.norm_le_one L v.maximalIdeal (⟨x i,hi i⟩ : 𝓞 L)
    refine le_antisymm (ciSup_le hv) ?_
    have he : v (y none) = 1 := by simp [y]
    rw [← he]
    exact le_ciSup (finite_range (fun j => v (y j))).bddAbove none
  have ha (v : InfinitePlace L) : (⨆ j, v (y j)) ≤ (2:ℝ)^H := by
    apply ciSup_le
    rintro (_|i)
    · simpa [y] using (one_le_pow₀ (n := H) (show (1:ℝ) ≤ 2 by norm_num))
    change v (x i) ≤ _
    rw [← v.norm_embedding_eq]
    exact hb i _
  have he (v : InfinitePlace L) : 0 ≤ ⨆ j, v (y j) :=
    (show 0 ≤ v (y none) by simp [y]).trans (le_ciSup (finite_range (fun j => v (y j))).bddAbove none)
  refine (Height.mulHeight_comp_le some y).trans ?_
  rw [NumberField.mulHeight_eq hy]
  simp only [hf,finprod_one,mul_one]
  rw [pow_mul,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (he v) _) (fun v _ => pow_le_pow_left₀ (he v) (ha v) _)

theorem tuple_bound {x : ι → L} (hp : ∀ i, Clear L N H (x i : ℂ)) (hn : 0 < N) (hd : N ≤ 2^D) :
    Height.mulHeight x ≤ (2:ℝ)^((D+H)*Module.finrank ℚ L) := by
  have hm (i) : IsIntegral ℤ ((N:L)*x i) ∧ ∀ σ : L →+* ℂ, ‖σ (x i)‖ ≤ (2:ℝ)^H := by
    obtain ⟨v,hv,he⟩ := hp i
    have : v = x i := Subtype.ext hv
    rwa [this] at he
  rw [← Height.mulHeight_smul_eq_mulHeight x (show (N:L) ≠ 0 by exact_mod_cast hn.ne')]
  refine tuple_integral (fun i => (hm i).1) fun i σ => ?_
  change ‖σ ((N:L)*x i)‖ ≤ _
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,pow_add]
  exact mul_le_mul (by exact_mod_cast hd) ((hm i).2 σ) (norm_nonneg _) (by positivity)

end Equation

end
end ZilberPink.Energy.Characters
