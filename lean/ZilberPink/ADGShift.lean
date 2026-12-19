import ZilberPink.ADGExpand

/-!
# Comparing the two nilpotent flows after a bounded translation
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {T : Mat r} {k : ℤ} {c : ℂ}

theorem shifted_first (hd : E.diff F T 1 c ∈ E.weight F k) (z t : ℂ) :
    E.twist F T z t - phase F.N (-(t-c*z))*T - z • E.diff F T 1 c ∈ E.weight F (k-1) := by
  let P := phase F.N (-(t-c*z))
  let D := z • E.diff F T 1 c
  have he : E.diff F T z (c*z) = D := by simp only [D,diff,one_smul,smul_sub,smul_smul,mul_comm z c]
  have hw : D ∈ E.weight F k := (E.weight F k).smul_mem z hd
  have hf := E.twist_first F (he.symm ▸ hw)
  rw [he] at hf
  have hP := E.weight_mul F (F.phase_weight (-(t-c*z))) hf
  have hD := E.weight_mul F (F.phase_lower (-(t-c*z))) hw
  have ha : E.twist F T z t = P * E.twist F T z (c*z) := by
    simp only [P,twist,← mul_assoc,← phase_add]
    rw [show -(t-c*z) + -(c*z) = -t by ring]
  change E.twist F T z t - P*T - D ∈ _
  rw [ha,show P*E.twist F T z (c*z) - P*T - D =
    P*(E.twist F T z (c*z) - T - D) + (P-1)*D by noncomm_ring]
  exact (E.weight F _).add_mem (E.mono F (by omega) hP) (E.mono F (by omega) hD)

theorem shifted_diff (b : ℂ) (he : phase F.N b*T ∈ E.filt F 0 ⊔ E.weight F k)
    (hd : E.diff F T 1 c ∈ E.weight F k) :
    E.diff F T 1 c ∈ E.filt F (-1) ⊔ E.weight F (k-1) := by
  let P := phase F.N b
  let D := E.diff F T 1 c
  have hh : E.diff F (P*T) 1 c = P*D := by
    simp only [D,diff,one_smul,mul_sub,mul_smul_comm,← mul_assoc]
    rw [show F.N * P = P * F.N from (Chains.phase_comm b).eq]
  have ht := E.diff_sup F he 1 c
  rw [hh] at ht
  have hw := E.weight_mul F (F.phase_lower b) hd
  change D ∈ _
  rw [show D = P*D - (P-1)*D by noncomm_ring]
  exact (E.filt F (-1) ⊔ E.weight F (k-1)).sub_mem ht (Submodule.mem_sup_right (E.mono F (by omega) hw))

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
