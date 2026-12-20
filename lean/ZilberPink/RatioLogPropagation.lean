import ZilberPink.RatioLogDisks
import ZilberPink.RatioLogNodes

/-!
# Propagation from small jets at consecutive integer nodes

Divide by a nodal product of half the jet order. On small circles
the unused half of each jet pays for the division. On the outside
circle the product gives exponential decay toward the inner disk.
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

variable {S T : ℕ} {M ρ : ℝ} {f : ℂ → ℂ}

theorem shifted {R r : ℝ} (h : DiskBound f R M) {z : ℂ} (hr : 0 < r) (hz : ‖z‖ + r ≤ R) :
    DiskBound (shift f z) r M := by
  have ha {w : ℂ} (hw : ‖w‖ ≤ r) : ‖z+w‖ ≤ R := (norm_add_le _ _).trans (by linarith)
  exact ⟨hr,fun w hw => (h.analytic _ (ha hw)).comp (analyticAt_const.add analyticAt_id),fun w hw => h.bound _ (ha hw)⟩

theorem extrapolate (hS : 0 < S) (hM : 1 ≤ M) (hr : 0 < ρ) (hρ : ρ ≤ 1/2)
    (h : DiskBound f (16*S) M)
    (hj : ∀ i < S, ∀ j < 2*T, ‖coefficient (shift f i) j‖ ≤ ρ^(2*T))
    (hb : (2*(T:ℝ)+2)*ρ^T * (16*S:ℝ)^(S*T) ≤ 1) :
    DiskBound f (2*S) (M/2^(S*T)) := by
  have hs : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hsmall (z : ℂ) (i : Fin S) (hz : ‖z-node i‖ ≤ ρ) :
      ‖f z‖*(16*S:ℝ)^(S*T) ≤ M*ρ^T := by
    have hk := shifted h (z:=node i) (by norm_num : (0:ℝ) < 1) (by linarith [node_le i])
    have hv := near_node hk hM hr hρ (hj _ i.isLt) hz
    rw [shift,add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,Nat.mul_comm 2 T,pow_mul,pow_two] at hv
    calc
      _ ≤ ((2*T+2)*M*(ρ^T*ρ^T))*(16*S:ℝ)^(S*T) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = (M*ρ^T)*((2*T+2)*ρ^T*(16*S:ℝ)^(S*T)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hb
  let g := fun z => f z / nodal S T z
  have hn {z : ℂ} (hz : ∀ i : Fin S, ρ ≤ ‖z-node i‖) := nodal_ne T (fun i => hr.trans_le (hz i))
  have htest {z : ℂ} (hz : ∀ i : Fin S, ρ ≤ ‖z-node i‖) :
      ‖g z‖ ≤ M/(8*S:ℝ)^(S*T) ↔ ‖f z‖*(8*S:ℝ)^(S*T) ≤ M*‖nodal S T z‖ := by
    unfold g
    rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (hn hz)) (by positivity)]
  have ha {z : ℂ} (hz : ‖z‖ < 16*S) (hi : ∀ i : Fin S, ρ < ‖z-node i‖) :
      ‖f z‖*(8*S:ℝ)^(S*T) ≤ M*‖nodal S T z‖ := by
    apply (htest fun i => (hi i).le).mp
    refine annular (fun w hw hh => (h.analytic w hw).div (analytic_nodal S T w) (hn hh)) ?_ ?_ hz hi
    · intro w hw hh
      exact (htest hh).mpr (mul_le_mul (h.bound w hw.le) (outer_nodal T hw) (by positivity) (by linarith))
    rintro w _ hh ⟨i,he⟩
    apply (htest hh).mpr
    have hl := (hsmall w i he.le).trans (mul_le_mul_of_nonneg_left (inner_nodal T hr hρ he) (by positivity))
    rw [show (16:ℝ)*S = 8*S*2 by ring,mul_pow] at hl
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(S*T))
    linarith only [hl]
  refine ⟨by positivity,fun z hz => h.analytic z (by linarith),fun z hz => ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hi : ∀ i : Fin S, ρ < ‖z-node i‖
  · have hh := (ha (by linarith) hi).trans (mul_le_mul_of_nonneg_left (upper_nodal T hz) (by positivity))
    rw [show (8:ℝ)*S = 2*(4*S) by ring,mul_pow,← mul_assoc] at hh
    exact le_of_mul_le_mul_right hh (by positivity)
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  refine (le_trans ?_ (hsmall z i hi)).trans (mul_le_of_le_one_right (by positivity) ?_)
  · gcongr
    linarith
  exact pow_le_one₀ hr.le (by linarith)

end
end ZilberPink.RatioLog
