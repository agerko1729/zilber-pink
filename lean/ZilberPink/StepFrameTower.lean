import ZilberPink.StepFrameMixed
import ZilberPink.StepFrameLower

/-!
# Change of the two scaled row frames before estimating the mixed determinant
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open DiskMetric Tower Module

theorem tower_mixed {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hτ : ∀ i, a (τ i) = w - a i) (hB : Polarized w a Q B) (hL : ∀ q, step a B q = step a L q)
    {k : ℕ} {T : List (Index k)} {y : Index k → ℝ} (hy : admissible y 1 T)
    (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Index k → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, normSq b m y T v ≤ C * sq w a Q B v ∧ sq w a Q B v ≤ C * normSq b m y T v)
    (W : Mat r) {D : ℝ} (hw : ∀ i j, ‖W i j‖ ≤ D) :
    let K := change b (fun i => factor y (m i) T) * matrix a τ p L
    ‖(rows a p id (W*K)).det‖^2 ≤ constant r C D * ‖K.det‖^2 := by
  let E := change b (fun i => factor y (m i) T)
  have hd : E.det ≠ 0 := change_det b _ (fun _ => factor_pos _ hy zero_lt_one)
  obtain ⟨hg,hp⟩ := polarized a τ p L hτ hB hL
  refine mixed_sq a p (P := E * projector a B p * E⁻¹) ?_
    (scaled_bound a p hB hd hC (by simpa only [E,size_change b m hy] using h)) hw
  exact intertwine a p hg hd hp
end
end ZilberPink.Coordinates.JointCusp.StepFrame
