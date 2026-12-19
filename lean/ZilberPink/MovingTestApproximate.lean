import ZilberPink.MovingTestRank
import ZilberPink.MovingTestFinite

/-!
# Finiteness near moving Hodge filtrations

The limiting filtration may move continuously if its projected
ranks do not increase. Uniformly small absolute errors before
projection then give small relative errors on every quotient.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Filter Set Module
open scoped Topology

variable {I : Type} [Fintype I] (D : Model I) (A : Space I →L[ℂ] Space I)

private theorem factor_test {j : ℕ} (hj : j ≤ D.d) :
    ∃ L : Space I →L[ℂ] Space I, ∀ v, L (D.J j v) = D.P j v := by
  let J := D.J j
  obtain ⟨R,hR⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  obtain ⟨L,hL⟩ := ((D.P j).comp R).exists_extend
  refine ⟨L.toContinuousLinearMap,fun v => ?_⟩
  have he : J (R (J.rangeRestrict v)) = J v := congrArg Subtype.val (LinearMap.congr_fun hR (J.rangeRestrict v))
  exact (LinearMap.congr_fun hL (J.rangeRestrict v)).trans (D.test_eq hj he)

noncomputable def projectedRank (j : ℕ) : ℕ := finrank ℂ ((D.J j).comp A.toLinearMap).range

theorem relative_of_approximate {j : ℕ} (hj : j ≤ D.d) (ha : ∀ w, D.P j (A w) = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝 (A,(0:ℝ)), D.projectedRank b.1 j ≤ D.projectedRank A j →
      ∀ u w, ‖u - b.1 w‖ ≤ b.2 → ‖D.P j u‖ ≤ ε * (1 + ‖D.J j u‖) := by
  let J := (D.J j).toContinuousLinearMap
  let P := (D.P j).toContinuousLinearMap
  obtain ⟨L,hL⟩ := D.factor_test hj
  have h := small_on_nearby_range (J.comp A) L (fun v => (hL (A v)).trans (ha v)) he
  have ht : Continuous (fun b : (Space I →L[ℂ] Space I) × ℝ => J.comp b.1) := continuous_const.clm_comp continuous_fst
  let C := ‖P‖ + ε * ‖J‖
  have hc : 0 < 1+C := by unfold C;positivity
  have hh : ∀ᶠ b in 𝓝 (A,(0:ℝ)), b.2 < ε/(1+C) :=
    (continuous_snd.tendsto (A,(0:ℝ))).eventually (gt_mem_nhds (div_pos he hc))
  filter_upwards [(ht.tendsto (A,(0:ℝ))).eventually h,hh] with b hb hh hr u w hdiff
  have h₁ : ‖P (b.1 w)‖ ≤ ε*‖J (b.1 w)‖ := by
    have hv : ‖L (D.J j (b.1 w))‖ ≤ ε*‖J (b.1 w)‖ := hb hr w
    rwa [hL] at hv
  have h₂ : ‖P u‖ ≤ ‖P (b.1 w)‖ + ‖P‖ * b.2 := by
    have h₃ := (P.le_opNorm (u - b.1 w)).trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg P))
    rw [map_sub] at h₃
    linarith only [h₃,norm_sub_norm_le (P u) (P (b.1 w))]
  have h₃ : ‖J (b.1 w)‖ ≤ ‖J u‖ + ‖J‖ * b.2 := by
    have h₄ := (J.le_opNorm (u - b.1 w)).trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg J))
    rw [map_sub,norm_sub_rev] at h₄
    linarith only [h₄,norm_sub_norm_le (J (b.1 w)) (J u)]
  change ‖P u‖ ≤ ε * (1 + ‖J u‖)
  rw [lt_div_iff₀ hc] at hh
  unfold C at hh
  nlinarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left h₃ he.le,(norm_nonneg _).trans hdiff]

theorem finite_near_moving (m : ℕ) (C : ℝ) (ha : ∀ j ≤ D.d, ∀ w, D.P j (A w) = 0) :
    ∃ (B : ℝ) (S : Finset (Space I)), ∀ᶠ b in 𝓝 (A,(0:ℝ)),
      (∀ j ≤ D.d, D.projectedRank b.1 j ≤ D.projectedRank A j) →
      ∀ (z : ℂ) (u w : Space I), B ≤ z.im → u ∈ D.W → Integral u → ‖D.J 0 u‖ ≤ C →
        ‖D.flow m z u - b.1 w‖ ≤ b.2 → u ∈ S ∧ D.N u = 0 ∧ D.P D.d u = 0 := by
  obtain ⟨B,ε,S,hε,hS⟩ := D.finite_relative m C
  refine ⟨B,S,?_⟩
  have h (j : ℕ) (hj : j ∈ Finset.range (D.d+1)) :=
    D.relative_of_approximate A (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hε
  filter_upwards [(eventually_all_finset _).mpr h] with b hb hr z u w hz hu hi hbound he
  exact hS z u hz hu hi hbound (fun j hj => hb j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (hr j hj) _ _ he)

end ZilberPink.Coordinates.WeightDescent.Model
