import ZilberPink.AVOrthogonal
import ZilberPink.AVCharacters

/-! # Additivity of the torus trace in a splitting -/

namespace ZilberPink.Coordinates.IntegralEmbedding

variable {r s t u : ℕ} (E : IntegralEmbedding r s) (F : IntegralEmbedding r t)
    (K : IntegralEmbedding r u) {P : Matrix (Fin s) (Fin r) ℂ}

private theorem trace_projection (hl : E.space ≤ F.space) (hp : P * E.A = 1)
    (H : Mat r) (S : Mat s) (hs : E.A * S = H * E.A) :
    (F.L * H * (E.A * P * F.A)).trace = S.trace := by
  have he : F.L * H * (E.A * P * F.A) = (F.L * E.A * S) * (P * F.A) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H, ← hs, Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc P F.A, Matrix.mul_assoc P (F.A * F.L), E.project_inclusion F hl, hp, Matrix.one_mul]

theorem trace_sum (hl : E.space ≤ F.space) (hp : P * E.A = 1)
    (hK : K.space = F.space ⊓ P.mulVecLin.ker)
    {H : Mat r} {S : Mat s} {T : Mat t} {U : Mat u}
    (hS : E.A * S = H * E.A) (hT : F.A * T = H * F.A) (hU : K.A * U = H * K.A) :
    T.trace = S.trace + U.trace := by
  have hkf : K.space ≤ F.space := by rw [hK]; exact inf_le_left
  have hz : P * K.A = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact (show K.A.mulVec v ∈ F.space ⊓ P.mulVecLin.ker from hK ▸ K.mem_space v).2
  let Q := K.L * (1 - E.A * P)
  have hq : Q * K.A = 1 := by
    unfold Q
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hz, Matrix.mul_zero, sub_zero, K.LA]
  have hm : F.A = E.A * P * F.A + K.A * Q * F.A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    let b := F.A.mulVec v
    let c := E.A.mulVec (P.mulVec b)
    have he : b - c ∈ K.space := by
      rw [hK]
      refine ⟨F.space.sub_mem (F.mem_space v) (hl (E.mem_space _)), ?_⟩
      change P.mulVec (b - c) = 0
      unfold c
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp, Matrix.one_mulVec, sub_self]
    simp only [Q, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    change b = c + K.A.mulVec (K.L.mulVec (b - c))
    rw [K.project he]
    abel
  have he : T = F.L * H * F.A := by rw [Matrix.mul_assoc, ← hT, ← Matrix.mul_assoc, F.LA, Matrix.one_mul]
  rw [he, hm, Matrix.mul_add, Matrix.trace_add, E.trace_projection F hl hp _ _ hS,
    K.trace_projection F hkf hq _ _ hU]

end ZilberPink.Coordinates.IntegralEmbedding
