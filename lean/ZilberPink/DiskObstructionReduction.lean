import ZilberPink.DiskObstructionFactors

/-!
# Reduction to irreducible integral equations
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates
variable {n : ℕ} {t : Vec n} {H A B C : ℝ} {p : ZPoly n}

def Obstruction (t : Vec n) (H A B : ℝ) : Prop :=
  ∀ (p : ZPoly n), p ≠ 0 → ∀ (m : ℕ), p.totalDegree ≤ m → height p ≤ m*A → loss p t H ≤ m*B

theorem Obstruction.mono (h : Obstruction t H A B) {A' B' : ℝ} (ha : A' ≤ A) (hb : B ≤ B') :
    Obstruction t H A' B' := fun p hp m hm hg =>
  (h p hp m hm (hg.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)))).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

theorem height_iff (hp : p ≠ 0) : height p ≤ C ↔ size (cast n p) 0 1 ≤ Real.exp C :=
  Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_size hp))

theorem loss_iff (hp : p ≠ 0) (hH : 2 ≤ H) (ht : ∀ i, ‖t i‖ ≤ Real.exp H) :
    loss p t H ≤ C ↔ Real.exp (-C) ≤ size (cast n p) t (Real.exp (-H)) := by
  rw [loss,neg_le,Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (rough hH ht hp))]

theorem obstruction_zero {t : Vec 0} (hH : 2 ≤ H) (hB : 0 ≤ B) : Obstruction t H A B := by
  intro p hp m _ _
  have h := loss_le hH (t:=t) (fun i => Fin.elim0 i) hp
  simp only [Nat.cast_zero,mul_zero,zero_mul] at h
  exact h.trans (mul_nonneg (Nat.cast_nonneg _) hB)

theorem scale_le (ha : 128 ≤ A) (hb : 1 ≤ B) : 2 ≤ B*A^16 ∧ B ≤ B*A^16 := by
  have hA : 1 ≤ A := by linarith
  have h : A ≤ A^16 := by simpa using pow_le_pow_right₀ hA (show 1 ≤ 16 by omega)
  exact ⟨(show 2 ≤ A^16 by linarith).trans (le_mul_of_one_le_left (by positivity) hb),
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ hA)⟩

theorem obstruction_of_irreducible (ha : 128 ≤ A) (hb : 1 ≤ B) (hn : 8*(n:ℝ) ≤ A)
    (ht : ∀ i, ‖t i‖ ≤ Real.exp B)
    (h : ∀ p : ZPoly n, Irreducible p → 0 < p.totalDegree → height p ≤ p.totalDegree*A^4 →
      loss p t (B*A^16) ≤ p.totalDegree*(B*A^14)) :
    Obstruction t (B*A^16) A (B*A^15) := by
  have hA : 1 ≤ A := by linarith
  have hB : 0 ≤ B := by linarith
  obtain ⟨hH,hBH⟩ := scale_le ha hb
  have hT i := (ht i).trans (Real.exp_le_exp.mpr hBH)
  have h₁ (p : ZPoly n) (hp : Irreducible p) (hd : 0 < p.totalDegree) :
      loss p t (B*A^16) ≤ B*A^14*p.totalDegree + B*A^13*height p := by
    rcases le_total (height p) (p.totalDegree*A^4) with hc|hc
    · refine (h p hp hd hc).trans ?_
      rw [mul_comm (p.totalDegree:ℝ)]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (height_nonneg hp.ne_zero))
    calc
      _ ≤ 4*n*p.totalDegree*(B*A^16) := loss_le hH hT hp.ne_zero
      _ ≤ A*p.totalDegree*(B*A^16) := by gcongr; linarith
      _ = B*A^13*(p.totalDegree*A^4) := by ring
      _ ≤ B*A^13*height p := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  intro p hp m hm hg
  have h₂ : 1 ≤ B*A^13 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hA)
  have hc : 8*(n:ℝ)*(1+B*A^13)+B*A^14 ≤ 3*B*A^14 := calc
    _ ≤ A*(2*(B*A^13))+B*A^14 := by gcongr; linarith
    _ = _ := by ring
  calc
    _ ≤ (8*n*(1+B*A^13)+B*A^14)*p.totalDegree + B*A^13*height p :=
      linear_of_irreducible hH hT (by positivity) h₁ hp
    _ ≤ (3*B*A^14)*m + B*A^13*(m*A) := by gcongr
    _ = 4*((m:ℝ)*B*A^14) := by ring
    _ ≤ A*(m*B*A^14) := by gcongr; linarith
    _ = _ := by ring

end
end ZilberPink.Precision.DiskObstruction
