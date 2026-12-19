import ZilberPink.FaceGrowthNorm

/-! # Comparing metrics at equal maximum height -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix DiskMetric NormedSpace

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {z : Vec k} {b t : ℝ}

def EqualHeightBound (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : Vec k × Vec d → Mat r) : Prop :=
  ∃ b L : ℝ, 0 < b ∧ 0 ≤ L ∧ ∀ t z u, Box z b t 0 → Box u b t 0 → ∀ v, star v = v →
    sq w a Q (H (z,0)) v ≤ L * sq w a Q (H (u,0)) v

theorem Pencils.equalHeightBound (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    {D : WeightEstimate.Chains (generator N (index 1))} (hc : CommonWeights N D) :
    EqualHeightBound w a Q H := by
  obtain ⟨b,C,hb,hC,he⟩ := h.common_norm hn hc 0
  refine ⟨b,C*C,zero_lt_one.trans hb,mul_nonneg hC.le hC.le,fun t z u hz hu v hv => ?_⟩
  rw [mul_assoc]
  exact (he t z 0 hz (by simp) v hv).2.trans (mul_le_mul_of_nonneg_left (he t u 0 hu (by simp) v hv).1 hC.le)

theorem Box.scale {l : ℕ} (hz : Box z b t 0) (hb : 0 ≤ b) (hl : 0 < l) : Box (scale (fun _ => l) z) b (l*t) 0 := by
  have he (i) : (JointCusp.scale (fun _ => l) z i).im = l * (z i).im := by simp [JointCusp.scale,Complex.mul_im]
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨i,hi⟩ := hz.attained
  refine ⟨fun j => ?_,fun j => ?_,⟨i,by rw [he,hi]⟩,fun j => ?_⟩
  · rw [he]
    exact (hz.low j).trans (le_mul_of_one_le_left (hb.trans (hz.low j)) hl')
  · rw [he]
    exact mul_le_mul_of_nonneg_left (hz.high j) (Nat.cast_nonneg l)
  simp [JointCusp.scale,Complex.mul_re,abs_nonpos_iff.mp (hz.width j)]

theorem Box.at_zero (hz : Box z b t 0) (hb : 0 < b) : (z,(0:Vec d)) ∈ region k d :=
  ⟨fun i => hb.trans_le (hz.low i),Metric.mem_ball_self zero_lt_one⟩

theorem Box.diagonal (hk : 0 < k) (ht : b ≤ t) : Box (((t:ℂ)*Complex.I) • index (1 : Fin k → ℕ)) b t 0 := by
  refine ⟨fun _ => ?_,fun _ => ?_,⟨⟨0,hk⟩,?_⟩,fun _ => ?_⟩ <;> simp [index,ht]

theorem exists_box_face (I : Finset (Fin k)) (hi : I.Nonempty) (hb : 0 < b) :
    ∃ u : Vec k, (∀ i, if i ∈ I then 0 ≤ (u i).im else 0 < (u i).im) ∧
      ∀ t : ℝ, b ≤ t → Box (rayAt I u ((t:ℂ)*Complex.I)) b t 0 := by
  let u := fun i => if i ∈ I then 0 else (b:ℂ)*Complex.I
  refine ⟨u,fun i => ?_,fun t ht => ?_⟩
  · by_cases h : i ∈ I <;> simp [u,h,hb]
  obtain ⟨i,hi⟩ := hi
  refine ⟨fun j => ?_,fun j => ?_,⟨i,by simp [rayAt_apply,u,hi]⟩,fun j => ?_⟩ <;>
    by_cases h : j ∈ I <;> simp [rayAt_apply,u,h,ht]

end ZilberPink.Coordinates.JointCusp
