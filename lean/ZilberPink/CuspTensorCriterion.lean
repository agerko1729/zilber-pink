import ZilberPink.CuspTensorBox

/-! # Recovering equality of face filtrations from the Hodge metric -/

namespace ZilberPink.Coordinates

open Filter Matrix WeightEstimate DiskMetric NormedSpace

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem WeightEstimate.Shift.level_le {H F : ℂ → Mat r} {N M : Mat r}
    (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N)
    (g : Shift w a Q F (exp M)) (gm : IsNilpotent M) (gr : M.map (starRingEnd ℂ) = M)
    (D : Chains N) (E : Chains M) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ᶠ t : ℝ in atTop, ∀ v, star v = v →
      sq w a Q (F ((t:ℂ)*Complex.I)) v ≤ L * sq w a Q (H ((t:ℂ)*Complex.I)) v) (j : ℤ) :
    D.level j ≤ E.level j := by
  obtain ⟨b,C,hC,hu⟩ := h.norm_comparison hn hr D 0
  obtain ⟨d,P,hP,hv⟩ := g.norm_comparison gm gr E 0
  refine D.level_le_of_comparison E hr (mul_nonneg hP.le (mul_nonneg hl hC.le)) ?_ j
  filter_upwards [hc,eventually_gt_atTop b,eventually_gt_atTop d] with t ht hb hd v vr
  let z := (t:ℂ)*Complex.I
  have hz : z.im = t := by simp [z]
  have h₁ := (hu z (hz.symm ▸ hb) (by simp [z]) v).2
  have h₂ := (hv z (hz.symm ▸ hd) (by simp [z]) v).1
  rw [hz] at h₁ h₂
  simp only [mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_left ((ht _ vr).trans (mul_le_mul_of_nonneg_left h₁ hl)) hP.le)

namespace JointCusp

theorem Pencils.commonWeights_iff {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (D : Chains (generator N (index 1))) :
    CommonWeights N D ↔ EqualHeightBound w a Q H := by
  refine ⟨h.equalHeightBound hn,?_⟩
  rintro ⟨b,L,hb,hL,hc⟩ I hi
  have hk : 0 < k := hi.choose.pos
  obtain ⟨u,hu,he⟩ := exists_box_face I hi hb
  have hd := h.ray hn (m := 1) (fun _ => zero_lt_one) (Metric.mem_ball_self zero_lt_one)
  have hf := h.face_shift hn I u hu (Metric.mem_ball_self zero_lt_one)
  have hm (m : Fin k → ℕ) := nilpotent_generator hn.commute hn.nilp (index m)
  have hr (m : Fin k → ℕ) : (generator N (index m)).map (starRingEnd ℂ) = generator N (index m) :=
    hn.rational_ray m (starRingAut (R := ℂ))
  obtain ⟨E⟩ := exists_chains (hn.rational_ray (faceIndex I)) (hm _)
  refine ⟨E,fun j => le_antisymm ?_ ?_⟩
  · apply hf.level_le (hm _) (hr _) hd (hm _) (hr _) E D hL
    exact (eventually_ge_atTop b).mono fun t ht => hc _ _ _ (Box.diagonal hk ht) (he _ ht)
  apply hd.level_le (hm _) (hr _) hf (hm _) (hr _) D E hL
  exact (eventually_ge_atTop b).mono fun t ht => hc _ _ _ (he _ ht) (Box.diagonal hk ht)

end JointCusp
end ZilberPink.Coordinates
