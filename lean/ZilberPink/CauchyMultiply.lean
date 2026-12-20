import ZilberPink.CauchyTestMap
import ZilberPink.WeightedPlaneNorm

/-!
# The compact support bounds the matrix coefficients uniformly in the weight
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

open WeightedPlane
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem bound_times (b : tests A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n (f : tests A),
    ‖lift (n+1) (times b.property.1 f)‖ ≤ C*‖lift n f‖ := by
  let u : Ω → ℂ := fun x => (h (A.proj x) : ℂ) * b.val x
  have ht : Continuous u :=
    (Complex.continuous_ofReal.comp (continuous_h.comp A.cont)).mul b.property.1.continuous
  obtain ⟨M,hm⟩ := b.property.2.exists_bound_of_continuousOn ht.continuousOn
  have hc (x) : ‖u x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport b.val
    · exact (hm x hx).trans (le_max_left _ _)
    simp [u,image_eq_zero_of_notMem_tsupport hx]
  refine ⟨_,le_max_right M 0,fun n f => lp_le (fun x => ?_)⟩
  let a := (h (A.proj x) : ℂ)
  change ‖a^(n+1) * (b.val x * f.val x)‖ ≤ max M 0 * ‖a^n * f.val x‖
  rw [show a^(n+1) * (b.val x * f.val x) = u x * (a^n * f.val x) by unfold u a; ring,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

theorem bound_terms (C : Coeff A ι) : ∃ c : ℝ, 0 ≤ c ∧ ∀ n f i,
    ‖lift (n+1) (terms C f i)‖ ≤ c * ‖lifts (lift n) f‖ := by
  choose b hb h using fun i j => bound_times (C i j)
  have hn (i) : 0 ≤ ∑ j, b i j := Finset.sum_nonneg fun j _ => hb i j
  refine ⟨∑ i, ∑ j, b i j,Finset.sum_nonneg (fun i _ => hn i),fun n f i => ?_⟩
  rw [terms,map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i)) (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (h i j n _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (lifts (lift n) f) j) (hb i j)

end CauchySystem
end
end ZilberPink.RiemannCover
