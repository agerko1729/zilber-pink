import ZilberPink.HorizontalJetOrbit
import ZilberPink.FlagSlice
import ZilberPink.RealGroupOrbit

/-!
# Orbit rank in the lowering cell

A lowering change of flag keeps the negative Hodge
subspace transverse to the parabolic. This gives a
rank bound uniform in the reference frame and the
rational group, even if both vary without a limit.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {H B R X : Mat r} {G : Set (Mat r)}

private theorem strict_mul_lower (h : ∀ i j, a j ≤ a i → X i j = 0)
    (hr : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) :
    ∀ i j, a j ≤ a i → (X * R) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : a k ≤ a i
  · rw [h _ _ he,zero_mul]
  have hk : j ≠ k := fun e => he (e ▸ hij)
  rw [hr _ _ (hij.trans (le_of_not_ge he)),Matrix.one_apply_ne hk.symm,mul_zero]

private theorem lower_mul_strict (hr : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (h : ∀ i j, a j ≤ a i → X i j = 0) :
    ∀ i j, a j ≤ a i → (R * X) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : a j ≤ a k
  · rw [h _ _ he,mul_zero]
  have hk : i ≠ k := fun e => he (e ▸ hij)
  rw [hr _ _ ((le_of_not_ge he).trans hij),Matrix.one_apply_ne hk,zero_mul]

theorem rank_le_of_lowering (hh : H.det ≠ 0) (hr : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hf : ∀ p, step a B p = step a (H * R) p)
    (hG : RationalGroup G) (hT : hodgeTorus w a H ⊆ G) :
    Filtered.rank (parabolicSpace a H) (lieSpace hG) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨W⟩ := exists_weights a
  let N := negative w H W
  let U := (lieSpace hG).map N
  have hU : U ≤ lieSpace hG := by
    rintro X ⟨Y,hY,rfl⟩
    exact negative_mem W hh hG hT hY
  have hu : IsUnit (H * R).det := by rw [Matrix.det_mul]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hh hr)
  have hz : U ⊓ parabolicSpace a B = ⊥ := by
    rw [parabolicSpace_eq_of_step_eq hf]
    apply bot_unique
    rintro X ⟨⟨Y,_,rfl⟩,hY⟩
    change N Y = 0
    have he : ∀ i j, a j ≤ a i → (H⁻¹ * N Y * H) i j = 0 := by
      intro i j hij
      exact (negative_entry w H W (isUnit_iff_ne_zero.mpr hh) Y i j).trans (if_neg (not_lt.mpr hij))
    have ht := strict_mul_lower (lower_mul_strict (LowerGauge.inv_lower hr hl) he) hl
    have hk := (lowerCoordinates_eq_zero_iff a (H * R) (N Y) hu).mpr hY
    apply sandwich_inj hu
    rw [map_zero]
    ext i j
    by_cases hij : a i < a j
    · exact congrFun hk ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
    change ((H * R)⁻¹ * N Y * (H * R)) i j = 0
    simpa only [Matrix.mul_inv_rev,mul_assoc] using ht i j (le_of_not_gt hij)
  have hd := Filtered.map_add_kernel N (lieSpace hG)
  rw [show N.ker = _ from negative_ker W hh] at hd
  change finrank ℂ U + _ = _ at hd
  refine le_trans ?_ (Filtered.rank_mono (parabolicSpace a B) hU)
  unfold Filtered.rank
  rw [hz,finrank_bot]
  omega

theorem eventually_rank_le_of_normalized (w : ℤ) (a : Fin r → ℤ) :
    ∀ᶠ R : Mat r in 𝓝 1, ∀ (H B : Mat r), H.det ≠ 0 →
      (∀ p, step a B p = step a (H * R) p) → ∀ G (hG : RationalGroup G), hodgeTorus w a H ⊆ G →
        Filtered.rank (parabolicSpace a H) (lieSpace hG) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  filter_upwards [LowerGauge.eventually_sliceCoordinates a (C := 1) (by simp)] with R hr H B hh hf G hG hT
  refine rank_le_of_lowering hh hr.1 hr.2.1 ?_ hG hT
  intro p
  have he := hr.2.2 p
  rw [one_mul] at he
  exact (hf p).trans (step_mul_congr H he.symm)

end
end ZilberPink.Coordinates
