import ZilberPink.StepFrameBounded
import ZilberPink.StepFrameDet

/-!
# The uniform determinant comparison for a pair of opposite filtration steps
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open DiskMetric Tower Module

theorem polarized {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hτ : ∀ i, a (τ i) = w - a i) (hB : Polarized w a Q B) (hL : ∀ q, step a B q = step a L q) :
    (matrix a τ p L).det ≠ 0 ∧ projector a B p = projector a (matrix a τ p L) p := by
  refine determinant_projector a τ p L B hτ hB.basis hL fun i => ?_
  rw [← hL]
  exact piece_le_step le_rfl (hB.realForm _ _ (column_in_piece a B i))

theorem intertwine {B E M : Mat r} (hg : M.det ≠ 0) (hd : E.det ≠ 0)
    (hp : projector a B p = projector a M p) :
    E * projector a B p * E⁻¹ * (E * M) = E * M * select a p := by
  have hx : projector a B p * M = M * select a p := by
    rw [hp,projector,op,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),mul_one]
    rfl
  rw [← mul_assoc,mul_assoc _ E⁻¹ E,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one,mul_assoc,hx,mul_assoc]
theorem tower_lower {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hτ : ∀ i, a (τ i) = w - a i) (hB : Polarized w a Q B) (hL : ∀ q, step a B q = step a L q)
    {k : ℕ} {T : List (Index k)} {y : Index k → ℝ} (hy : admissible y 1 T)
    (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Index k → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, normSq b m y T v ≤ C * sq w a Q B v ∧ sq w a Q B v ≤ C * normSq b m y T v)
    (l : Fin r → Fin r) :
    let K := change b (fun i => factor y (m i) T) * matrix a τ p L
    ‖(rows a p l K).det‖ ≤ ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (1+C)^r) * ‖K.det‖ := by
  let E := change b (fun i => factor y (m i) T)
  have hd : E.det ≠ 0 := change_det b _ (fun _ => factor_pos _ hy zero_lt_one)
  obtain ⟨hg,hp⟩ := polarized a τ p L hτ hB hL
  refine lower_det a p l (P := E * projector a B p * E⁻¹) ?_
    (scaled_bound a p hB hd hC (by simpa only [E,size_change b m hy] using h))
  exact intertwine a p hg hd hp

end
end ZilberPink.Coordinates.JointCusp.StepFrame
