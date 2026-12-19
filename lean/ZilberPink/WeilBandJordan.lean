import ZilberPink.ACVGrowth
import ZilberPink.WeilBandGrade

/-! # Commutator estimates in the rational Jordan grading -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix Module WeightEstimate SplitLimit
open scoped Topology

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B A N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

theorem limit_entries {F : Family r} (hf : ∀ s t, Limit (fun n => D.B.coord s ((F n).mulVec (D.B t)))) : Limit F := by
  choose c hc using hf
  let M := LinearMap.toMatrix' (D.B.constr ℂ (fun t => ∑ s, c s t • D.B s))
  refine ⟨M,D.tendsto_matrix fun t => ?_⟩
  rw [show M = _ from rfl,LinearMap.toMatrix'_mulVec,Basis.constr_basis]
  simpa only [Basis.coord_apply,D.B.sum_repr] using tendsto_finsetSum Finset.univ (fun s _ => (hc s t).smul_const (D.B s))

theorem recover_entry (F : Family r) (s t : D.Index) (n : ℕ) :
    D.B.coord s ((recover (D.change hr) F n).mulVec (D.B t)) =
      (radius n:ℂ)^(D.grade t-D.grade s) * D.B.coord s ((F n).mulVec (D.B t)) := by
  rw [recover,← mulVec_mulVec,← mulVec_mulVec]
  simp only [Chains.change,Chains.dilation]
  rw [D.graded_basis,mulVec_smul,D.graded_coord,map_smul,smul_eq_mul,_root_.inv_zpow,zpow_sub₀ (radius_ne n)]
  ring

theorem limit_upper (ha : ∀ s t, D.grade s < D.grade t → D.B.coord s (A.mulVec (D.B t)) = 0) :
    Limit (recover (D.change hr) (fun _ => A)) := by
  refine limit_entries D fun s t => ?_
  simp only [recover_entry]
  rcases lt_trichotomy (D.grade s) (D.grade t) with h|h|h
  · simp only [ha s t h,mul_zero];exact limit_const _
  · simp only [h,sub_self,_root_.zpow_zero,one_mul];exact limit_const _
  exact ⟨_,(negative_power (sub_neg.mpr h)).mul_const _⟩

theorem graded (h : Relations w a Q B N D.Y) : Graded (D.change hr) N (grade w a B) := by
  have hy : Limit (recover (D.change hr) (fun _ => D.Y)) := by
    refine limit_upper D hr fun s t hs => ?_
    have he : s ≠ t := fun h => hs.ne (congrArg D.grade h)
    simp [D.Y_basis,Basis.coord_apply,he]
  apply graded_of_comm hy _ (limit_upper D hr (h.triangular D))
  · rw [show SplitLimit.comm N (grade w a B) = -SplitLimit.comm (grade w a B) N by simp [SplitLimit.comm],h.lower_comm D,neg_smul,neg_neg]
  rw [show SplitLimit.comm N D.Y = -(D.Y*N-N*D.Y) by simp [SplitLimit.comm],h.bracket,neg_smul,neg_neg]

theorem recover_n (n : ℕ) : (D.change hr n).v * N * (D.change hr n).l = (height n:ℂ) • N := by
  have hp := D.dilation_comm (radius n) (radius_ne n)
  change (D.change hr n).l * _ = N * (D.change hr n).l at hp
  rw [mul_assoc,← hp,← mul_assoc,(D.change hr n).vl,one_mul,height,Complex.ofReal_pow]

end
end ZilberPink.Coordinates.WeilBand
