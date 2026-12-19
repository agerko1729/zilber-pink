import ZilberPink.MTDirectSum
import ZilberPink.PeriodRank

/-!
# The kernel of a block flag differential
-/

namespace ZilberPink.Coordinates.HodgeSum

open Set Module
noncomputable section

variable {r s d : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ)
    (A : Vec d → Mat r) (B : Vec d → Mat s)

private theorem step_zero {n : ℕ} {c : Fin n → ℤ} {C : Mat n} {p : ℤ} :
    (0 : Vec n) ∈ step c C p := ⟨0,fun _ _ => rfl,Matrix.mulVec_zero _⟩

theorem flagKernel_block :
    flagKernel (Fin.append a b) (fun t => block (A t) (B t)) = flagKernel a A ∩ flagKernel b B := by
  ext v
  let C := fun t => block (A t) (B t)
  have ht : tangent C v = block (tangent A v) (tangent B v) := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [tangent,C,block_ll,block_lr,block_rl,block_rr]
  let P := fun j => (fun i => tangent C v i j) ∈ step (Fin.append a b) (C 0) (Fin.append a b j)
  have hl (j : Fin r) : P (Fin.castAdd s j) ↔ (fun i => tangent A v i j) ∈ step a (A 0) (a j) := by
    simp only [P,ht,C,mem_step,Fin.append_left,left,right,Function.comp_def,block_ll,block_rl]
    exact and_iff_left step_zero
  have hr (j : Fin s) : P (Fin.natAdd r j) ↔ (fun i => tangent B v i j) ∈ step b (B 0) (b j) := by
    simp only [P,ht,C,mem_step,Fin.append_right,left,right,Function.comp_def,block_lr,block_rr]
    exact and_iff_right step_zero
  exact ⟨fun h => ⟨fun j => (hl j).mp (h _),fun j => (hr j).mp (h _)⟩,
    fun h j => Fin.addCases (fun i => (hl i).mpr (h.1 i)) (fun i => (hr i).mpr (h.2 i)) j⟩

theorem dim_le_flagRanks (ha : (A 0).det ≠ 0) (hb : (B 0).det ≠ 0)
    (h : flagKernel (Fin.append a b) (fun t => block (A t) (B t)) ⊆ {0}) :
    d ≤ flagRank a A + flagRank b B := by
  rw [flagKernel_block] at h
  let F := (flagDerivative a A).rangeRestrict.prod (flagDerivative b B).rangeRestrict
  have hi : Function.Injective F := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    apply h
    exact ⟨(flagDerivative_eq_zero_iff ha v).mp (congrArg (fun x => x.1.val) hv),
      (flagDerivative_eq_zero_iff hb v).mp (congrArg (fun x => x.2.val) hv)⟩))
  simpa only [Vec,finrank_pi,Fintype.card_fin,finrank_prod,flagRank] using F.finrank_le_finrank_of_injective hi

end
end ZilberPink.Coordinates.HodgeSum
