import ZilberPink.ACWRelation

/-!
# A commutator identity for the two real operators

Apply the Hodge grading to the bracket relation by
the Jacobi identity and evaluate against a vector
in the positive definite Hodge metric.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

theorem jacobi (A U V : Mat r) : comm A (comm U V) = comm (comm A U) V + comm U (comm A V) := by
  unfold comm
  noncomm_ring

theorem comm_scale₁ (c : ℂ) (U V : Mat r) : comm (c • U) V = c • comm U V := by
  simp only [comm,smul_sub,smul_mul_assoc,mul_smul_comm]

theorem comm_scale₂ (c : ℂ) (U V : Mat r) : comm U (c • V) = c • comm U V := by
  simp only [comm,smul_sub,smul_mul_assoc,mul_smul_comm]

theorem Relations.balance (h : Relations w a Q B N Y) :
    comm Y (sharp w a B Y) + (4:ℂ) • comm N (sharp w a B N) = (-2:ℂ) • (Y + sharp w a B Y) := by
  let P := grade w a B
  let t := 2*Complex.I
  have he : t*t = -4 := by unfold t; linear_combination 4 * Complex.I_mul_I
  have hY : comm P Y = t • (N + sharp w a B N) := h.grade_y
  have hN : t • comm P N = Y + sharp w a B Y := h.grade_n
  calc
    _ = (-4:ℂ) • comm (N + sharp w a B N) N + comm Y (Y + sharp w a B Y) := by
      simp only [comm,add_mul,mul_add]
      module
    _ = t • comm P (comm Y N) := by
      rw [jacobi,hY,smul_add,comm_scale₁,smul_smul,he,← comm_scale₂ t Y,hN]
    _ = _ := by rw [show comm Y N = (-2:ℂ) • N from h.bracket,comm_scale₂,smul_comm,hN]

theorem pos (h : Polarized w a Q B) : (weilForm w a Q B).PosDef := weil_posDef h

theorem inner_add (H : Mat r) (u v t : Vec r) :
    innerR H u (v+t) = innerR H u v + innerR H u t := by
  simp [innerR,mulVec_add,dotProduct_add]

theorem inner_comm_sharp (hB : Polarized w a Q B) {T : Mat r} (h : skew Q T) (v : Vec r) :
    let H := weilForm w a Q B
    let U := sharp w a B T
    innerR H v ((comm T U).mulVec v) =
      innerR H (U.mulVec v) (U.mulVec v) - innerR H (T.mulVec v) (T.mulVec v) := by
  dsimp only
  rw [comm,sub_mulVec,inner_sub,← mulVec_mulVec,← mulVec_mulVec,
    inner_comm (pos hB).1 v (T.mulVec _),sharp_adjoint hB h,sharp_adjoint hB h v]

theorem Relations.balance_real (h : Relations w a Q B N Y) (u : Vec r) :
    let H := weilForm w a Q B
    let v := (sharp w a B Y).mulVec u
    let t := (sharp w a B N).mulVec u
    innerR H v v - innerR H (Y.mulVec u) (Y.mulVec u) +
      4*(innerR H t t - innerR H (N.mulVec u) (N.mulVec u)) = -4*innerR H u (Y.mulVec u) := by
  have e := congrArg (fun T : Mat r => innerR (weilForm w a Q B) u (T.mulVec u)) h.balance
  dsimp only at e
  rw [add_mulVec,smul_mulVec,smul_mulVec,add_mulVec,inner_add,
    show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,show (-2:ℂ) = ((-2:ℝ):ℂ) by norm_num,
    inner_scale,inner_scale,inner_add,inner_comm_sharp h.pol h.y,inner_comm_sharp h.pol h.n,
    ← sharp_adjoint h.pol h.y u u,inner_comm (pos h.pol).1 (Y.mulVec u) u] at e
  dsimp only
  linarith only [e]

end
end ZilberPink.Coordinates.SplitLimit
