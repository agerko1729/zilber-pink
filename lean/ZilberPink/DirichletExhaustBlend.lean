import ZilberPink.DirichletExhaustOrder

/-!
# Energy of an interpolation between comparable metrics
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Hermitian Set
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {r : ℕ} {H K : Mat r} {a d b : ℝ}

def blend (a : ℝ) (H K : Mat r) := a • H + (1-a) • K

def blendVel (a e : ℝ) (H K V W : Mat r) := blend a V W + e • (H-K)

def blendCost (r : ℕ) (d b : ℝ) := 4 * d⁻¹^2 * (b^2+1) * r

theorem blendCost_nonneg (r : ℕ) (d b : ℝ) : 0 ≤ blendCost r d b := by unfold blendCost; positivity

theorem blend_pos (h : H.PosDef) (k : K.PosDef) (hs : a ∈ Icc 0 1) : (blend a H K).PosDef := by
  rcases hs.1.eq_or_lt with rfl | hp
  · simpa [blend] using k
  exact (h.smul hp).add_posSemidef (k.posSemidef.smul (sub_nonneg.mpr hs.2))

private theorem scale_le (h : H ≤ K) (ha : 0 ≤ a) : a • H ≤ a • K := by
  rw [Matrix.le_iff,← smul_sub]
  exact (Matrix.le_iff.mp h).smul ha

theorem blend_lower (k : K.PosDef) (hd : d ≤ 1) (hk : d • K ≤ H) (ha : a ∈ Icc 0 1) :
    d • K ≤ blend a H K := by
  have h : d • K ≤ K := by
    rw [Matrix.le_iff,show K - d • K = (1-d) • K by rw [sub_smul,one_smul]]
    exact k.posSemidef.smul (sub_nonneg.mpr hd)
  calc
    _ = a • (d • K) + (1-a) • (d • K) := by rw [← add_smul,add_sub_cancel,one_smul]
    _ ≤ _ := add_le_add (scale_le hk ha.1) (scale_le h (sub_nonneg.mpr ha.2))

private theorem part_le (h : H.PosDef) (k : K.PosDef) (ha : 0 ≤ a) (hk : a • H ≤ K) (X : Mat r) :
    cartanSq K (a • X) ≤ cartanSq H X := by
  rcases ha.eq_or_lt with rfl | hp
  · rw [cartanSq_real_smul,zero_pow (by decide),zero_mul]
    exact cartanSq_nonneg h X
  calc
    _ ≤ cartanSq (a • H) (a • X) := cartanSq_anti (h.smul hp) k hk _
    _ = _ := by rw [cartanSq_scale h _ hp.ne',cartanSq_real_smul,← mul_assoc,← mul_pow,
      inv_mul_cancel₀ hp.ne',one_pow,one_mul]

theorem blend_le (h : H.PosDef) (k : K.PosDef) (ha : a ∈ Icc 0 1) (V W : Mat r) :
    cartanSq (blend a H K) (blend a V W) ≤ 2 * (cartanSq H V + cartanSq K W) := by
  have hg := blend_pos h k ha
  have hk := sub_nonneg.mpr ha.2
  have hu := part_le h hg ha.1 (le_add_of_nonneg_right (k.posSemidef.smul hk).nonneg) V
  have hv := part_le k hg hk (le_add_of_nonneg_left (h.posSemidef.smul ha.1).nonneg) W
  exact (cartanSq_add hg _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num))

theorem difference_le (h : H.PosDef) (k : K.PosDef) (hb : 0 ≤ b) (hu : H ≤ b • K) :
    cartanSq K (H-K) ≤ 2 * (b^2 + 1) * r := by
  have hv := cartanSq_mono k h.posSemidef (k.posSemidef.smul hb) hu
  rw [cartanSq_real_smul,cartanSq_self k] at hv
  have he := cartanSq_add k H ((-1:ℝ) • K)
  rw [cartanSq_real_smul,cartanSq_self k,neg_one_smul,← sub_eq_add_neg] at he
  linarith only [he,hv]

theorem blendVel_le (h : H.PosDef) (k : K.PosDef) (ha : a ∈ Icc 0 1)
    (hd : d ∈ Ioc 0 1) (hb : 0 ≤ b) (hl : d • K ≤ H) (hu : H ≤ b • K)
    (e : ℝ) (V W : Mat r) :
    cartanSq (blend a H K) (blendVel a e H K V W) ≤
      4 * (cartanSq H V + cartanSq K W) + blendCost r d b * e^2 := by
  have hg := blend_pos h k ha
  have h₁ := blend_le h k ha V W
  have h₂ := cartanSq_anti (k.smul hd.1) hg (blend_lower k hd.2 hl ha) (H-K)
  rw [cartanSq_scale k _ hd.1.ne'] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (difference_le h k hb hu) (sq_nonneg _))
  have h₄ := cartanSq_add hg (blend a V W) (e • (H-K))
  rw [cartanSq_real_smul] at h₄
  unfold blendVel blendCost
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_left h₃ (sq_nonneg e)]

end
end ZilberPink.Energy.Dirichlet
