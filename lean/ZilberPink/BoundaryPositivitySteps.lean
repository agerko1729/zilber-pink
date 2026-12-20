import ZilberPink.PolarizationSum
import ZilberPink.OrbitRank

/-! Isotropic and opposed filtrations in a fixed vector space. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set SplitAnalytic
open scoped Topology
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w p : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B H C : Mat r}

def Isotropic (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) : Prop :=
  ∀ p v u, v ∈ step a B p → u ∈ step a B (w+1-p) → pairing Q v u = 0

theorem same_steps (hB : B.det ≠ 0) (hC : C.det ≠ 0) (h : ∀ j, C.col j ∈ step a B (a j)) :
    ∀ p, step a B p = step a C p := by
  apply (flagMatch_eq_zero a hB hC).mp
  funext ⟨i,j⟩
  change (if a i < a j then (B.adjugate*C) i j else 0) = 0
  split
  · rename_i hij
    have he := (mem_step_iff a B (isUnit_iff_ne_zero.mpr hB) _ _).mp (h j) i hij.not_ge
    change (B⁻¹*C) i j = 0 at he
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hB)
  rfl

theorem star_apply (T : Mat r) (v : Vec r) :
    (T.map (starRingEnd ℂ)).mulVec (star v) = star (T.mulVec v) :=
  funext fun i => ((starRingEnd ℂ).map_mulVec T v i).symm

theorem star_pair (v u : Vec r) : pairing Q (star v) (star u) = star (pairing Q v u) := by
  simp [pairing,star_sum,star_mul,mul_comm]

theorem Isotropic.orthogonal (h : Isotropic w a Q B)
    (hr : ∀ p v, v ∈ piece a B p → star v ∈ piece a B (w-p))
    (p q : ℤ) (v u : Vec r) (hv : v ∈ piece a B p) (hu : u ∈ piece a B q) (hn : p+q ≠ w) :
    pairing Q v u = 0 := by
  rcases lt_or_gt_of_ne hn with hl|hl
  · have he := h (w-p) _ _ (piece_le_step le_rfl (hr _ _ hv))
      (piece_le_step (by omega : w+1-(w-p) ≤ w-q) (hr _ _ hu))
    rwa [star_pair,star_eq_zero] at he
  exact h p _ _ (piece_le_step le_rfl hv) (piece_le_step (by omega) hu)

def opposite (a : Fin r → ℤ) (H T : Mat r) (p : ℤ) := projector a (adapted a p H T) p

theorem opposite_continuous (hH : H.det ≠ 0) (p : ℤ) :
    ContinuousAt (fun T => opposite a H T p) 1 := by
  have ha : Continuous (adapted a p H) := by
    apply continuous_matrix
    intro i j
    by_cases hj : p ≤ a j
    · simp only [adapted,if_pos hj];fun_prop
    · simp only [adapted,if_neg hj];fun_prop
  have hi : ContinuousAt Inv.inv (adapted a p H 1) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv',adapted_one]
    exact continuousAt_inv₀ hH
  exact (ha.continuousAt.mul continuousAt_const).mul (hi.comp ha.continuousAt)

theorem opposite_blocks (h : Polarized w a Q H) (p : ℤ) :
    ∀ᶠ T : Mat r in 𝓝 1, ∀ v : Vec r, (opposite a H T p).mulVec v ∈ step a (T*H) p ∧
      star (v - (opposite a H T p).mulVec v) ∈ step a (T*H) (w+1-p) := by
  have ha : Continuous (adapted a p H) := by
    apply continuous_matrix
    intro i j
    by_cases hj : p ≤ a j
    · simp only [adapted,if_pos hj];fun_prop
    · simp only [adapted,if_neg hj];fun_prop
  have hd : (adapted a p H 1).det ≠ 0 := by rw [adapted_one];exact h.basis
  filter_upwards [ha.matrix_det.continuousAt.eventually_ne hd] with T hT v
  let A := adapted a p H T
  let u := A⁻¹.mulVec v
  have he : A.mulVec u = v := by rw [show u = _ from rfl,mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hT),one_mulVec]
  have h₁ : (opposite a H T p).mulVec v = ∑ j, (above p (a j) * u j) • A.col j := by
    unfold opposite projector op
    rw [←mulVec_mulVec]
    funext i
    simp only [mulVec,dotProduct,mul_diagonal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col_apply]
    exact Finset.sum_congr rfl fun j _ => by change A i j * _ * u j = _;ring
  have h₂ : v = ∑ j, u j • A.col j := by
    rw [←he]
    funext i
    simp [mulVec,dotProduct,mul_comm]
  rw [h₁]
  constructor
  · apply (stepSpace a (T*H) p).sum_mem
    intro j _
    by_cases hj : p ≤ a j
    · have ht : A.col j = (T*H).col j := funext fun i => if_pos hj
      rw [ht]
      exact (stepSpace a (T*H) p).smul_mem _ (piece_le_step hj (column_in_piece a _ j))
    rw [above,if_neg hj,zero_mul,zero_smul]
    exact Submodule.zero_mem _
  rw [h₂,← Finset.sum_sub_distrib,star_sum]
  apply (stepSpace a (T*H) (w+1-p)).sum_mem
  intro j _
  by_cases hj : p ≤ a j
  · rw [above,if_pos hj,one_mul,sub_self,star_zero]
    exact Submodule.zero_mem _
  have he : A.col j = star (T.mulVec (star (H.col j))) := funext fun i => if_neg hj
  rw [above,if_neg hj,zero_mul,zero_smul,sub_zero,star_smul,he,star_star]
  apply Submodule.smul_mem
  change _ ∈ step _ _ _
  rw [step,columnSpace_mul]
  exact ⟨_,piece_le_step (by omega) (h.realForm _ _ (column_in_piece a H j)),rfl⟩

end
end ZilberPink.Coordinates.BoundaryPositivity
