import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Mul

/-!
# Real invariant lines for the unit circle

A continuous circle character has norm one by compactness. A real
character therefore squares to one. Since every circle element is
a square, the character is trivial. On an invariant line one
nonzero coordinate suffices to recover the character continuously.
-/

namespace ZilberPink.Coordinates

theorem norm_one_iff_star_inv (z : ℂ) : ‖z‖ = 1 ↔ z ≠ 0 ∧ star z = z⁻¹ := by
  constructor
  · intro hz
    let t : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    exact ⟨t.coe_ne_zero, (Circle.coe_inv_eq_conj t).symm⟩
  · rintro ⟨hz, hs⟩
    apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
    calc
      ‖z‖ ^ 2 = ‖z * star z‖ := by rw [norm_mul, norm_star, pow_two]
      _ = 1 ^ 2 := by rw [hs, mul_inv_cancel₀ hz, norm_one, one_pow]

/-- A real-valued continuous character of the circle is trivial. -/
theorem circle_character_eq_one (c : Circle → ℂ) (hc : Continuous c)
    (hone : c 1 = 1) (hmul : ∀ t u, c (t * u) = c t * c u)
    (hr : ∀ t, star (c t) = c t) (t : Circle) : c t = 1 := by
  obtain ⟨u, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have hh (s : Circle) : ‖c s‖ ≤ ‖c u‖ := hmax (Set.mem_univ s)
  have hu : 0 < ‖c u‖ := lt_of_lt_of_le (by simp [hone]) (hh 1)
  have hle (s : Circle) : ‖c s‖ ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hu).mp
    simpa only [hmul, norm_mul, one_mul] using hh (s * u)
  have hn (s : Circle) : ‖c s‖ = 1 := by
    refine le_antisymm (hle s) ?_
    calc
      1 = ‖c s‖ * ‖c s⁻¹‖ := by rw [← norm_mul, ← hmul, mul_inv_cancel, hone, norm_one]
      _ ≤ ‖c s‖ := mul_le_of_le_one_right (norm_nonneg _) (hle _)
  have hs (s : Circle) : c s * c s = 1 := by
    obtain ⟨h₀, hi⟩ := (norm_one_iff_star_inv _).mp (hn s)
    calc
      c s * c s = c s * star (c s) := by rw [hr]
      _ = 1 := by rw [hi, mul_inv_cancel₀ h₀]
  obtain ⟨r, rfl⟩ := Circle.exp_surjective t
  rw [← add_halves r, Circle.exp_add, hmul, hs]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A continuous real matrix representation of the unit circle fixes
each real vector spanning an invariant complex line. -/
theorem circle_fixes_line (A : ℂ → Matrix I I ℂ) (v : I → ℂ)
    (hone : A 1 = 1)
    (hmul : ∀ t u : ℂ, t ≠ 0 → star t = t⁻¹ → u ≠ 0 → star u = u⁻¹ →
      A (t * u) = A t * A u)
    (hc : ∀ i j, ContinuousOn (fun t => A t i j) {t : ℂ | t ≠ 0 ∧ star t = t⁻¹})
    (hr : ∀ t : ℂ, t ≠ 0 → star t = t⁻¹ → (A t).map (starRingEnd ℂ) = A t)
    (hv : v ≠ 0) (hvr : star v = v)
    (hline : ∀ t : ℂ, t ≠ 0 → star t = t⁻¹ → ∃ d : ℂ, (A t).mulVec v = d • v)
    (z : ℂ) (hz : z ≠ 0) (hzs : star z = z⁻¹) : (A z).mulVec v = v := by
  have hu (t : Circle) : (t : ℂ) ≠ 0 ∧ star (t : ℂ) = (t : ℂ)⁻¹ :=
    (norm_one_iff_star_inv _).mp t.norm_coe
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let c : Circle → ℂ := fun t => (A t).mulVec v i / v i
  have hact (t : Circle) : (A t).mulVec v = c t • v := by
    obtain ⟨d, hd⟩ := hline t (hu t).1 (hu t).2
    simp [c, hd, hi]
  have hcont : Continuous c := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro j _
    exact ((hc i j).comp_continuous continuous_subtype_val hu).mul continuous_const
  have h₁ : c 1 = 1 := by simp [c, hone, hi]
  have hm (t u : Circle) : c (t * u) = c t * c u := by
    apply (smul_left_inj hv).mp
    rw [← hact, Circle.coe_mul, hmul _ _ (hu t).1 (hu t).2 (hu u).1 (hu u).2,
      ← Matrix.mulVec_mulVec, hact u, Matrix.mulVec_smul, hact t, smul_smul, mul_comm]
  have hs (t : Circle) : star (c t) = c t := by
    have he : star ((A t).mulVec v) = ((A t).map (starRingEnd ℂ)).mulVec (star v) :=
      funext fun j => (starRingEnd ℂ).map_mulVec (A t) v j
    rw [hr _ (hu t).1 (hu t).2, hvr, hact, star_smul, hvr] at he
    exact (smul_left_inj hv).mp he
  let t : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr ((norm_one_iff_star_inv z).mpr ⟨hz, hzs⟩)⟩
  change (A t).mulVec v = v
  rw [hact t, circle_character_eq_one c hcont h₁ hm hs t, one_smul]

end ZilberPink.Coordinates
