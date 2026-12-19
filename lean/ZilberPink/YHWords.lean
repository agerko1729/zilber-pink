import ZilberPink.YHSpectrum

/-!
# A common logarithmic bound extends along a word
-/

namespace ZilberPink.Energy.Hermitian

open Matrix

variable {r : ℕ} {f : Vec r → ℝ} {A B : Mat r} {D E : ℝ}

theorem Growth.mul (hA : Growth f A D) (hB : Growth f B E) : Growth f (A * B) (D + E) := by
  intro v hv
  rw [← mulVec_mulVec] at hv ⊢
  have hb : B.mulVec v ≠ 0 := fun h => hv (by rw [h, mulVec_zero])
  linarith only [hA _ hv, hB _ hb]

theorem Growth.mono (ha : Growth f A D) (h : D ≤ E) : Growth f A E :=
  fun v hv => (ha v hv).trans (add_le_add_right h _)

theorem Growth.word {F : Type*} [Monoid F] (ρ : F →* Mat r) (w : List F)
    (h : ∀ a ∈ w, Growth f (ρ a) D) : Growth f (ρ w.prod) (w.length * D) := by
  induction w with
  | nil => simp [Growth]
  | cons a w ih =>
    have hm := (h a (List.mem_cons_self ..)).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa only [List.prod_cons, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm D] using hm

theorem Growth.log_trace (ha : Growth f A D) (hf : LogHomogeneous f) (hd : 0 ≤ D) :
    Real.log (1 + ‖A.trace‖) ≤ Real.log (1 + r) + D := by
  have hr : 0 < 1 + (r : ℝ) := by positivity
  have he : 1 ≤ Real.exp D := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hd
  have h : 1 + ‖A.trace‖ ≤ (1 + r) * Real.exp D := by
    rw [add_mul, one_mul]
    exact add_le_add he (ha.trace hf)
  have hh := Real.log_le_log (show 0 < 1 + ‖A.trace‖ by positivity) h
  rwa [Real.log_mul hr.ne' (Real.exp_ne_zero _), Real.log_exp] at hh

end ZilberPink.Energy.Hermitian
