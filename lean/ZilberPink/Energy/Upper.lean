import ZilberPink.Energy.Integrals
import ZilberPink.Energy.Lifting

/-!
# Upper mass bound from the finite-area region in §3.3

The estimate uses integration by parts, the bound on the gradient of log
energy, and the constraints on the two cutoffs. The finite measure is the
area restricted to the region that injects into the finite cover.
-/

namespace ZilberPink.Energy

open MeasureTheory Filter

/-- Inputs for the upper bound. `psiGrad` and `chiGrad` majorize the
magnitudes of the cutoff derivatives. `parts` is the integration by
parts inequality after applying the bound for the gradient of `E/(1+E)`
and the fact that the cutoffs take values in the unit interval. -/
structure CutoffEstimate (Ω : Type*) [MeasurableSpace Ω] (D T A U V L I : ℝ) where
  area : Measure Ω
  finite : IsFiniteMeasure area
  e : Ω → ℝ
  psiGrad : Ω → ℝ
  chiGrad : Ω → ℝ
  pos : ∀ᵐ x ∂area, 0 < e x
  psi_nn : ∀ᵐ x ∂area, 0 ≤ psiGrad x
  chi_nn : ∀ᵐ x ∂area, 0 ≤ chiGrad x
  chi_le : ∀ᵐ x ∂area, chiGrad x ≤ L
  transition : ∀ᵐ x ∂area, chiGrad x ≠ 0 → A / 2 ≤ e x
  psi_int : Integrable psiGrad area
  psi_bound : (∫ x, psiGrad x ∂area) ≤ U * D / T
  area_bound : area.real Set.univ ≤ V * D
  parts : I ≤ ∫ x, (psiGrad x + chiGrad x) * (e x / (1 + e x) ^ 2) ∂area

variable {Ω : Type*} [MeasurableSpace Ω]

/-- No factor from the possibly infinite character cover occurs. -/
theorem CutoffEstimate.mass_upper {D T A U V L I : ℝ}
    (s : CutoffEstimate Ω D T A U V L I) (hD : 0 ≤ D) (hT : 0 < T) (hA : 0 < A)
    (hL : 0 ≤ L) :
    I ≤ max U (2 * V * L) * D * (T⁻¹ + A⁻¹) := by
  letI := s.finite
  have hnn : ∀ᵐ x ∂s.area,
      0 ≤ (s.psiGrad x + s.chiGrad x) * (s.e x / (1 + s.e x) ^ 2) := by
    filter_upwards [s.psi_nn, s.chi_nn, s.pos] with x hψ hχ he
    positivity
  have hle : ∀ᵐ x ∂s.area,
      (s.psiGrad x + s.chiGrad x) * (s.e x / (1 + s.e x) ^ 2) ≤
        s.psiGrad x + L * (2 / A) := by
    filter_upwards [s.psi_nn, s.chi_le, s.pos, s.transition] with x hψ hχ he ht
    have hw : s.e x / (1 + s.e x) ^ 2 ≤ 1 := by
      apply (div_le_one (by positivity)).2
      nlinarith
    rw [add_mul]
    apply add_le_add
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hψ
    · by_cases hz : s.chiGrad x = 0
      · rw [hz, zero_mul]; positivity
      · exact mul_le_mul hχ (transition_bound hA (ht hz)) (by positivity) hL
  calc
    _ ≤ _ := s.parts
    _ ≤ ∫ x, s.psiGrad x + L * (2 / A) ∂s.area :=
      integral_mono_of_nonneg hnn (s.psi_int.add (integrable_const _)) hle
    _ = (∫ x, s.psiGrad x ∂s.area) + s.area.real Set.univ * (L * (2 / A)) := by
      rw [integral_add s.psi_int (integrable_const _), integral_const, smul_eq_mul]
    _ ≤ U * D / T + V * D * (L * (2 / A)) :=
      add_le_add s.psi_bound (mul_le_mul_of_nonneg_right s.area_bound (by positivity))
    _ = U * D * T⁻¹ + (2 * V * L) * D * A⁻¹ := by ring
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- The measured estimates on each moving generator supply the precise
input for the quantitative and asymptotic lifting criteria. -/
theorem pathEstimates_of_integrals {G X : Type*} [Group G] [MulAction G X]
    {c : Constants} {b : Parameters} {m R P U V L : ℝ} {S : Set G} {H : Subgroup G} {x : X}
    (hgen : Subgroup.closure S = H)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hstep : R * P = c.step) (hu : max U (2 * V * L) ≤ c.upper)
    (hs : ∀ T A, Admissible c b m T A → ∀ g ∈ S, g • x ≠ x →
      ∃ s : MeasuredChain Ω b.E R P, (s.last + 1 : ℕ) ≤ c.count * b.d * b.p * b.K ∧
        Nonempty (CutoffEstimate Ω (b.d * b.p) T A U V L (∫ y, s.test y ∂s.lap))) :
    PathEstimates c b m S H x := by
  refine ⟨hgen, ?_⟩
  intro T A ha g hg hn
  obtain ⟨s, hs', ⟨u⟩⟩ := hs T A ha g hg hn
  have hT : 0 < T := (mul_pos c.depth_pos (zero_lt_one.trans_le b.hK)).trans_le ha.depth
  have hA : 0 < A := by linarith [ha.cutoff, b.hE]
  have hd : 0 < b.d := zero_lt_one.trans_le b.hd
  have hp : 0 < b.p := zero_lt_one.trans_le b.hp
  rw [← hstep]
  refine ⟨_, s.chain b.hE hR, hs', ?_⟩
  calc
    _ ≤ max U (2 * V * L) * (b.d * b.p) * (T⁻¹ + A⁻¹) :=
      u.mass_upper (by positivity) hT hA hL
    _ ≤ c.upper * (b.d * b.p) * (T⁻¹ + A⁻¹) := by gcongr
    _ = _ := by ring

end ZilberPink.Energy
