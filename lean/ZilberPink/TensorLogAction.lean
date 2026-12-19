import ZilberPink.TensorLogRoot

/-!
# The tensor representation intertwines the full logarithmic action
-/

namespace ZilberPink.Coordinates.JointCusp

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Elementwise
variable {k d r p q : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H : Vec k × Vec d → Mat r}

open Twist

theorem tensor_action {J : Fin k → Mat (size r p q w)} (hn : Logs N) (hj : Logs J)
    (he : ∀ i, rep p q w (exp (N i)) = exp (J i)) (z : Vec k) :
    rep p q w (action N z) = action J z := by
  have h (S : Finset (Fin k)) :
      rep p q w (exp (∑ i ∈ S, z i • N i)) = exp (∑ i ∈ S, z i • J i) := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      rw [action_insert hn.commute hi,action_insert hj.commute hi,rep_mul,ih,
        tensor_phase (hn.nilp i) (hj.nilp i) (he i)]
  exact h Finset.univ

theorem Pencils.tensor_logs (hn : Logs N) {e : Fin k → RationalChange (size r p q w)}
    (h : Pencils 0 (tag p q w a) (liftRep p q w Q) (rep p q w ∘ H) (fun i => (e i).l))
    (hi : ∀ i, (e i).integral) (he : ∀ i, (e i).l = rep p q w (exp (N i))) :
    ∃ J : Fin k → Mat (size r p q w), Logs J ∧ ∀ i, rep p q w (exp (N i)) = exp (J i) := by
  obtain ⟨n,J,hp,hj,hs⟩ := h.exists_uniform_logs hi
  refine ⟨_,hj.divide n,fun i => ?_⟩
  have he' := (congrArg (· ^ n) (he i)).symm.trans (hs i).symm
  simpa only [phase,one_smul] using tensor_phase_div (hn.nilp i) (hj.nilp i) hp he' 1

end
end ZilberPink.Coordinates.JointCusp
