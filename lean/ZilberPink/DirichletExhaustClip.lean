import ZilberPink.DirichletExhaustOrder

/-!
# Clipping one positive metric relative to another

The two additions with an intervening inversion bound the
result above and below by multiples of the reference.
The cost in the squared speed is independent of the cutoff.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Hermitian
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {r : ℕ} {H K : Mat r} {s : ℝ}

def invVel (H V : Mat r) := -(H⁻¹ * V * H⁻¹)

theorem cartanSq_invVel (h : H.PosDef) (V : Mat r) : cartanSq H⁻¹ (invVel H V) = cartanSq H V := by
  simp only [invVel,cartanSq,nonsing_inv_nonsing_inv _ (unitdet h),conjTranspose_neg,neg_mul,mul_neg,
    neg_neg,conjTranspose_mul,h.inv.isHermitian.eq,mul_assoc,← mul_assoc H H⁻¹,
    mul_nonsing_inv _ (unitdet h),one_mul]
  rw [trace_mul_comm H⁻¹]
  simp only [mul_assoc]

theorem cartanSq_plus (h : H.PosDef) (k : K.PosDef) (hs : 0 < s) (V W : Mat r) :
    cartanSq (H + s • K) (V + s • W) ≤ 2 * (cartanSq H V + cartanSq K W) := by
  have hk := k.smul hs
  have hh := h.add hk
  have h₁ := cartanSq_anti h hh (le_add_of_nonneg_right hk.posSemidef.nonneg) V
  have h₂ := cartanSq_anti hk hh (le_add_of_nonneg_left h.posSemidef.nonneg) (s • W)
  rw [cartanSq_scale k _ hs.ne',cartanSq_real_smul K,← mul_assoc,← mul_pow,inv_mul_cancel₀ hs.ne',
    one_pow,one_mul] at h₂
  linarith only [cartanSq_add hh V (s • W),h₁,h₂]

def clip (s : ℝ) (H K : Mat r) := (H⁻¹ + s • K⁻¹)⁻¹ + s • K

def clipVel (s : ℝ) (H K V W : Mat r) :=
  invVel (H⁻¹ + s • K⁻¹) (invVel H V + s • invVel K W) + s • W

theorem clip_pos (h : H.PosDef) (k : K.PosDef) (hs : 0 < s) : (clip s H K).PosDef :=
  (h.inv.add (k.inv.smul hs)).inv.add (k.smul hs)

theorem clip_bounds (h : H.PosDef) (k : K.PosDef) (hs : 0 < s) :
    s • K ≤ clip s H K ∧ clip s H K ≤ (s⁻¹ + s) • K := by
  have hk := k.inv.smul hs
  have hpos := h.inv.add hk
  have hu := inv_mono hk hpos (le_add_of_nonneg_left h.inv.posSemidef.nonneg)
  rw [inv_scale k.inv hs.ne',nonsing_inv_nonsing_inv _ (unitdet k)] at hu
  rw [clip,add_smul]
  exact ⟨le_add_of_nonneg_left hpos.inv.posSemidef.nonneg,add_le_add_left hu _⟩

theorem clip_bound (h : H.PosDef) (k : K.PosDef) (hs : 0 < s) (V W : Mat r) :
    cartanSq (clip s H K) (clipVel s H K V W) ≤ 4 * cartanSq H V + 6 * cartanSq K W := by
  have h₁ := cartanSq_plus h.inv k.inv hs (invVel H V) (invVel K W)
  rw [cartanSq_invVel h,cartanSq_invVel k] at h₁
  have hpos := h.inv.add (k.inv.smul hs)
  have h₂ := cartanSq_plus hpos.inv k hs (invVel (H⁻¹ + s • K⁻¹) (invVel H V + s • invVel K W)) W
  rw [cartanSq_invVel hpos] at h₂
  unfold clip clipVel
  linarith only [h₁,h₂]

theorem clip_zero (h : H.PosDef) (K : Mat r) : clip 0 H K = H := by
  simp [clip,nonsing_inv_nonsing_inv _ (unitdet h)]

theorem clipVel_zero (h : H.PosDef) (K V W : Mat r) : clipVel 0 H K V W = V := by
  simp only [clipVel,zero_smul,add_zero,invVel,neg_mul,mul_neg,neg_neg,
    nonsing_inv_nonsing_inv _ (unitdet h),mul_assoc,nonsing_inv_mul _ (unitdet h),mul_one,
    ← mul_assoc H H⁻¹,mul_nonsing_inv _ (unitdet h),one_mul]

end
end ZilberPink.Energy.Dirichlet
