import ZilberPink.TowerGrowthLines

/-! # Vectors with prescribed growth in a tower of heights -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix DiskMetric WeightEstimate Tower

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {A : Fin k → Mat r} (h : Pencils w a Q H A)
    (T : List (Tower.Index k)) (m : Tower.Index k → ℤ) (R : ℝ)

namespace Pencils

def Control (_ : Pencils w a Q H A) (T : List (Tower.Index k)) (m : Tower.Index k → ℤ) (R b C : ℝ) (v : Vec r) : Prop :=
  ∀ y, admissible y b T → ∀ z, InStrip z y T R → ∀ u, ‖u‖ ≤ 1/2 → sq w a Q (H (z,u)) v ≤ C * factor y m T

theorem Control.mono {h : Pencils w a Q H A} {T : List (Tower.Index k)} {m : Tower.Index k → ℤ} {R b c C L : ℝ} {v : Vec r}
    (hv : h.Control T m R b C v) (hb : b ≤ c) (hc : 0 < c) (hC : C ≤ L) : h.Control T m R c L v := by
  intro y hy z hz u hu
  exact (hv y (admissible_mono hy hb) z hz u hu).trans (mul_le_mul_of_nonneg_right hC (factor_pos m hy hc).le)

def growth : Submodule ℂ (Vec r) where
  carrier := {v | ∃ b C, 1 < b ∧ 0 ≤ C ∧ h.Control T m R b C v}
  zero_mem' := by
    refine ⟨2,0,by norm_num,le_rfl,fun _ _ _ _ _ _ => ?_⟩
    simp [DiskMetric.sq,MetricCompact.quadratic]
  add_mem' := by
    rintro v u ⟨b,L,hb,hL,hv⟩ ⟨c,C,hc,hC,hu⟩
    refine ⟨max b c,2*(L+C),hb.trans_le (le_max_left ..),by positivity,fun y hy z hz x hx => ?_⟩
    have hp := (h.marked _ (hz.inside hy (by positivity) hx)).1
    have hs := hv y (admissible_mono hy (le_max_left ..)) z hz x hx
    have ht := hu y (admissible_mono hy (le_max_right ..)) z hz x hx
    rw [mul_assoc,add_mul]
    exact (sq_sum hp v u).trans (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by norm_num))
  smul_mem' := by
    rintro t v ⟨b,C,hb,hC,hv⟩
    refine ⟨b,‖t‖^2*C,hb,by positivity,fun y hy z hz x hx => ?_⟩
    rw [sq_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv y hy z hz x hx) (by positivity)

theorem control_finite {ι : Type} [Finite ι] (u : ι → Vec r) (m : ι → Tower.Index k → ℤ)
    (hu : ∀ i, u i ∈ h.growth T (m i) R) :
    ∃ b C, 1 < b ∧ 0 ≤ C ∧ ∀ i, h.Control T (m i) R b C (u i) := by
  choose b C hb hC hc using hu
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  obtain ⟨L,hL⟩ := (Set.finite_range C).bddAbove
  refine ⟨max B 2,max L 0,lt_of_lt_of_le (by norm_num) (le_max_right ..),le_max_right ..,fun i => ?_⟩
  exact (hc i).mono ((hB (Set.mem_range_self _)).trans (le_max_left ..)) (by positivity)
    ((hL (Set.mem_range_self _)).trans (le_max_left ..))

end Pencils
end ZilberPink.Coordinates.JointCusp
