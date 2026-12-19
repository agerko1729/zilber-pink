import ZilberPink.StripOperatorLower

/-!
# On actual periods the polynomial numerator recovers the two operators
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)}
  {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H F : Vec k × Vec d → Mat r}
  (h : Pencils w a Q H (fun i => NormedSpace.exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
  (D : FaceSystem N) (hτ : ∀ i, a (τ i) = w-a i)
  {e : ℤ → Tower.Index k → ℤ} {T : List (Tower.Index k)}

include h hF hτ

theorem actual : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z, down z = x.1 → (∀ i, 0 < (z i).im) →
    denominator a τ (action N z * F x) ≠ 0 ∧ ∀ q v i,
    scalar w a τ q N F v i (arg z x.2) (Y z) =
      denominator a τ (action N z * F x) * (test w a q (H (z,x.2)) N z).mulVec v i := by
  have hu : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), x.2 ∈ Metric.ball 0 1 :=
    continuousAt_snd.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hF.branches,hu] with x hx hu
  intro z hz hs
  have hb := (h.marked (z,x.2) ⟨hs,hu⟩).1
  have hL := hx z hz
  have he : WeilBand.Splits w a (action N z * F x) (H (z,x.2)) :=
    ⟨hb.basis,fun p => (hL p).symm,fun p v hv => by
      rw [hL]
      exact piece_le_step le_rfl (hb.realForm p v hv)⟩
  have hd := numerator_eq a τ _ _ hτ he.det he.steps
    (fun j => he.conjugate _ _ (column_in_piece a _ j)) (eigen w false)
  refine ⟨hd.1,fun q v i => ?_⟩
  have hh : (arg z x.2).1 = x := Prod.ext hz rfl
  rw [scalar,orbit,Z_arg,hh,probe_eq hτ he,smul_mulVec,Pi.smul_apply,smul_eq_mul]
end
end ZilberPink.Coordinates.JointCusp.StripOperator
