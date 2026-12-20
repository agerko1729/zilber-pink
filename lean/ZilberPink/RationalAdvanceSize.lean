import ZilberPink.StepFrameDet

/-! Entry bounds for an integral Gram determinant. -/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter
open scoped Topology
noncomputable section


variable {n s t : ℕ}

private theorem entry_mul {A : Matrix (Fin s) (Fin n) ℂ} {B : Matrix (Fin n) (Fin t) ℂ}
    {U V : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ U) (hb : ∀ i j, ‖B i j‖ ≤ V) (i j) :
    ‖(A * B) i j‖ ≤ (n:ℝ) * (U * V) := by
  calc
    _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, U * V := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
    _ = _ := by simp

theorem gram_bound {s n : ℕ} (hs : s ≤ n) (A : Matrix (Fin n) (Fin s) ℤ)
    (S : Matrix (Fin n) (Fin n) ℤ) {H M : ℕ}
    (ha : ∀ i j, ‖(A i j:ℂ)‖ ≤ H) (hm : ∀ i j, ‖(S i j:ℂ)‖ ≤ M) :
    (A.transpose * S * A).det.natAbs ≤ n.factorial * ((1+n)^2*(1+M))^n * (1+H)^(2*n) := by
  let f := Int.castRingHom ℂ
  let G := A.transpose * S * A
  let a := A.map f
  let m := S.map f
  have he : f.mapMatrix G = a.transpose * m * a := by
    change G.map f = _
    rw [show G = A.transpose * S * A from rfl,Matrix.map_mul,Matrix.map_mul,transpose_map]
  let b := (1+(n:ℝ))^2*(1+(M:ℝ))
  let c := b*(1+(H:ℝ))^2
  have hc : 1 ≤ c := by
    have hh (k : ℕ) : 1 ≤ 1+(k:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hh n)) (hh M)) (one_le_pow₀ (hh H))
  have ht : ∀ i j, ‖(f.mapMatrix G) i j‖ ≤ c := by
    rw [he]
    intro i j
    calc
      _ ≤ (n:ℝ)*((n:ℝ)*((H:ℝ)*(M:ℝ))*(H:ℝ)) :=
        entry_mul (entry_mul (fun i j => ha j i) hm) ha i j
      _ = (n:ℝ)^2*(M:ℝ)*(H:ℝ)^2 := by ring
      _ ≤ c := by unfold c b;gcongr <;> linarith
  have hb := JointCusp.StepFrame.det_bound ht
  rw [Fintype.card_perm,Fintype.card_fin,←f.map_det] at hb
  have hv : (G.det.natAbs:ℝ) = ‖f G.det‖ := by
    change _ = ‖(G.det:ℂ)‖
    simp only [Nat.cast_natAbs,Int.cast_abs,Complex.norm_intCast]
  have hd : (G.det.natAbs:ℝ) ≤ n.factorial * b^n * (1+(H:ℝ))^(2*n) := calc
    _ ≤ (s.factorial:ℝ)*c^s := hv.le.trans hb
    _ ≤ (n.factorial:ℝ)*c^n := mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hs))
      (pow_le_pow_right₀ hc hs) (by positivity) (by positivity)
    _ = _ := by rw [show c = b*(1+(H:ℝ))^2 from rfl,mul_pow,pow_mul,mul_assoc]
  unfold b G at hd
  exact_mod_cast hd

end
end ZilberPink.Coordinates.RationalAdvance
