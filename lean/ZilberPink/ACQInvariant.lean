import ZilberPink.ACQPeriodic
import ZilberPink.ACIDual

/-!
# Bounded Hodge norm on invariant vectors
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Matrix FixedPart PuncturedLine DiskMetric
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {A : Mat r}

structure Shift (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (A : Mat r) : Prop where
  horizontal : ∀ z : ℂ, 0 < z.im → HorizontalAt w a Q H z
  shift : ∀ z : ℂ, 0 < z.im → H (z+1) = A * H z
  real : A.map (starRingEnd ℂ) = A
  isometry : ∀ u v, pairing Q (A.mulVec u) (A.mulVec v) = pairing Q u v

theorem star_action (ha : A.map (starRingEnd ℂ) = A) (v : Vec r) :
    star (A.mulVec v) = A.mulVec (star v) := by
  funext i
  change (starRingEnd ℂ) (A.mulVec v i) = _
  rw [(starRingEnd ℂ).map_mulVec,ha]
  rfl

theorem Shift.transport (h : Shift w a Q H A) {z : ℂ} (hz : 0 < z.im) (v : Vec r) :
    sq w a Q (H (z+1)) (A.mulVec v) = sq w a Q (H z) v := by
  have hstep (p) : A.mulVec '' step a (H z) p = step a (H (z+1)) p := by
    rw [h.shift z hz]; exact (columnSpace_mul ..).symm
  have hi := intertwine_torusOperator (h.horizontal z hz).1
    (h.horizontal (z+1) (by simpa using hz)).1 h.real hstep Complex.I
  unfold DiskMetric.sq MetricCompact.quadratic weilForm
  simp only [← mulVec_mulVec,dotProduct_transpose_mulVec,← pairing_eq_dotProduct]
  rw [star_action h.real,mulVec_mulVec,hi,← mulVec_mulVec,h.isometry]

theorem Shift.invariant_bound (h : Shift w a Q H A) {v : Vec r} (hv : star v = v)
    (he : A.mulVec v = v) : ∃ b C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b < z.im → sq w a Q (H z) v ≤ C := by
  by_cases hn : v = 0
  · exact ⟨0,0,le_rfl,fun _ _ => by simp [hn,DiskMetric.sq,MetricCompact.quadratic]⟩
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,hp,hD⟩ := J.exists_good_pencil
  let u := fun z => (J.pencil e hp).potential Q (H z) v
  have hu (z : ℂ) (hz : 0 < z.im) : u z = -((sq w a Q (H z) v)^(-e)) := by
    change -((J.pencil e hp).total Q (H z) v ^ (-e)) = _
    rw [J.total_weil hp (h.horizontal _ hz).1 hv]
    rfl
  have hu' (z : ℂ) (hz : 0 < z.im) : u (z+1) = u z := by
    have ht := h.transport hz v
    rw [he] at ht
    rw [hu _ (by simpa using hz),hu _ hz,ht]
  obtain ⟨b,m,hm,hb⟩ := bound_periodic hu' fun g x hg hx => by
    have ht : ∀ᶠ t in 𝓝 x, HorizontalAt w a Q (H ∘ g) t := by
      filter_upwards [hg.eventually_analyticAt,
        (Complex.continuous_im.continuousAt.comp hg.continuousAt).eventually (lt_mem_nhds hx)] with t ht hz
      exact HodgeMinors.horizontal_comp (h.horizontal _ hz) ht
    exact disk_potential ht hD hv hn
  refine ⟨max 0 b,(-m)^(-e⁻¹),Real.rpow_nonneg (neg_pos.mpr hm).le _,fun z hz => ?_⟩
  have hz' := (le_max_left _ _).trans_lt hz
  have ht := sq_pos (h.horizontal z hz').1 hn
  have he' := hb z ((le_max_right _ _).trans_lt hz)
  rw [hu z hz'] at he'
  calc
    _ = ((sq w a Q (H z) v)^(-e))^(-e⁻¹) := by rw [← Real.rpow_mul ht.le,neg_mul_neg,mul_inv_cancel₀ hp.ne',Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (neg_pos.mpr hm) (by linarith only [he']) (neg_nonpos.mpr (inv_nonneg.mpr hp.le))

end ZilberPink.Coordinates.WeightEstimate
