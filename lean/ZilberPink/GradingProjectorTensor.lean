import ZilberPink.FMForm
import ZilberPink.GradingProjectorTrace
import ZilberPink.ACDSingle

/-!
# An endomorphism commutes with the Hodge torus precisely when its tensor is balanced
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

open Tensor EndHodge
variable {w : ℤ}

theorem balanced_single (hB : B.det ≠ 0) (u : Vec r) :
    Tensor.Balanced 0 a B (singleWord u) ↔ u ∈ piece a B 0 := by
  have hi (i : Fin r) : weight 0 a (singleIndex i) ≠ 0 ↔ a i ≠ 0 := by
    simp only [weight,Tensor.label,singleIndex,Fin.sum_univ_one,Option.elim_some,sub_zero]
    omega
  unfold Tensor.Balanced
  rw [rho_singleWord,show (u ∈ piece a B 0) ↔ _ from FiniteMonodromy.mem_columns hB _ _]
  constructor
  · intro h i hn
    have he := h _ ((hi i).mpr hn)
    rwa [singleWord_index] at he
  intro h s hs
  by_cases he : s ∈ range singleIndex
  · obtain ⟨i,rfl⟩ := he
    rw [singleWord_index,h _ ((hi _).mp hs)]
  exact singleWord_other _ he

def vector (c : ℂ) (X : Mat r) : Word (r*r) 1 1 → ℂ := singleWord (pack (c • X))

theorem integral_vector {c : ℂ} {X : Mat r} (h : FixedSpan.Integral (c • X)) : IntegralVec (vector c X) :=
  integral_singleWord (fun i => h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem act_fixed {X T : Mat r} (hT : T.det ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    (action T).mulVec (pack (c • X)) = pack (c • X) ↔ Commute X T := by
  have h := isUnit_iff_ne_zero.mpr hT
  rw [← (unpackEquiv r).injective.eq_iff]
  change unpack ((EndHodge.pair T T⁻¹).mulVec (pack (c • X))) = unpack (pack (c • X)) ↔ X*T = T*X
  rw [unpack_mulVec,unpack_pack,mul_smul_comm,smul_mul_assoc,smul_right_inj hc]
  constructor
  · intro he
    simpa only [mul_assoc,nonsing_inv_mul T h,mul_one] using (congrArg (fun A => A*T) he).symm
  intro he
  rw [←he,mul_assoc,mul_nonsing_inv T h,mul_one]

theorem balanced_vector (h : Polarized w a Q B) {c : ℂ} (hc : c ≠ 0) (X : Mat r) :
    Tensor.Balanced 0 (EndHodge.label a) (action B) (vector c X) ↔
      ∀ z ≠ 0, Commute X (torusOperator w a B z) := by
  have hb := (EndHodge.polarized h).basis
  rw [vector,balanced_single hb,weightZero_piece_iff hb]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have hn := (rational_pointGroup w a B h.basis).det_ne (torus_le_pointGroup _ _ _ (torusOperator_mem w a B h.basis hz))
  rw [zpow_zero,one_smul,←action_torusOperator w a h.basis hz,act_fixed hn hc]

end
end ZilberPink.Coordinates.GradingProjector
