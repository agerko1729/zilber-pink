import ZilberPink.DirichletAdjoint

/-!
# Uniformly accretive matrices

The lower bound uses both the input and output. It is unchanged
under inversion and preserved by convex combinations.
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Accretive (A : Matrix ι ι ℂ) : Prop := ∀ x : ι → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A.mulVec x).re

def Sector (b : ℝ) (A : Matrix ι ι ℂ) : Prop :=
  ∀ x : ι → ℂ, b*(‖x‖^2+‖A.mulVec x‖^2) ≤ (star x ⬝ᵥ A.mulVec x).re

variable {A B : Matrix ι ι ℂ} {b u v : ℝ}

omit [DecidableEq ι] in
theorem accretive_of_posDef (h : A.PosDef) : Accretive A :=
  fun _ hx => (h.dotProduct_mulVec_pos hx).1

omit [DecidableEq ι] in
theorem Sector.accretive (h : Sector b A) (hb : 0 < b) : Accretive A := by
  intro x hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  exact lt_of_lt_of_le (by positivity) (h x)

theorem Accretive.unit (h : Accretive A) : IsUnit A.det := by
  apply isUnit_iff_ne_zero.mpr
  intro h0
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have ht := h x hx
  simp only [he,dotProduct_zero,Complex.zero_re,lt_self_iff_false] at ht

theorem Sector.inverse (h : Sector b A) (hb : 0 < b) : Sector b A⁻¹ := by
  intro x
  have he := h (A⁻¹.mulVec x)
  rw [mulVec_mulVec,mul_nonsing_inv _ (h.accretive hb).unit,one_mulVec,
    star_dotProduct,Complex.star_def,Complex.conj_re,add_comm] at he
  exact he

omit [DecidableEq ι] in
theorem Sector.convex (ha : Sector b A) (hc : Sector b B) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1) : Sector b (u • A + v • B) := by
  intro x
  have hnorm (y z : ι → ℂ) : ‖u • y + v • z‖^2 ≤ u*‖y‖^2 + v*‖z‖^2 := by
    have he := norm_add_le (u • y) (v • z)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv] at he
    apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    have hh : (u*‖y‖+v*‖z‖)^2 + (u*v)*(‖y‖-‖z‖)^2 = (u+v)*(u*‖y‖^2+v*‖z‖^2) := by ring
    rw [hs,one_mul] at hh
    linarith only [hh,mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖y‖-‖z‖))]
  have he := mul_le_mul_of_nonneg_left (hnorm (A.mulVec x) (B.mulVec x)) hb
  have hsum : u*(b*‖x‖^2)+v*(b*‖x‖^2) = b*‖x‖^2 := by rw [← add_mul,hs,one_mul]
  simp only [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  linarith only [he,hsum,mul_le_mul_of_nonneg_left (ha x) hu,mul_le_mul_of_nonneg_left (hc x) hv]

theorem Sector.entry (h : Sector b A) (hb : 0 < b) (i j : ι) : ‖A i j‖ ≤ 1/b := by
  have ht := h (Pi.single j 1)
  have he : star (Pi.single j 1 : ι → ℂ) = Pi.single j 1 := by ext k; simp [Pi.single_apply]
  rw [he,mulVec_single_one,single_one_dotProduct] at ht
  have hz : b*‖A.col j‖^2 ≤ ‖A.col j‖ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hb.le).trans
      (ht.trans ((Complex.re_le_norm _).trans (norm_le_pi_norm (A.col j) j)))
  apply (norm_le_pi_norm (A.col j) i).trans
  apply (le_div_iff₀ hb).mpr
  rcases (norm_nonneg (A.col j)).eq_or_lt with hc|hc
  · simp [← hc]
  apply le_of_mul_le_mul_right _ hc
  linarith only [hz]

end
end ZilberPink.Energy.Dirichlet.Weighted
