import ZilberPink.WeilTraceNearby
import ZilberPink.CharacterZero

/-!
# Uniform energy at the target of a change of marking

Either all traces are bounded by the rank, or the energy of the
transported character is positive. The inverse energy bound
uses only the target configuration.
-/

namespace ZilberPink.Energy.Characters.Plane

open Set PathCover Coordinates AffineLine

theorem exists_nearHodge_budget (r : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X : Plane) {χ : X.G → ℤ}, χ ∈ X.nearHodge r →
      ∀ {t K : ℝ}, Cut.PuncturedLine X.cover X.P (PathCover.point X.w) t → 1 + (X.P.card:ℝ) ≤ K → t ≤ K →
        TraceOver X r χ ∧ ((∀ a, |χ a| ≤ (r:ℤ)) ∨
          Positive X r χ ∧ 1 + 4*value X r χ ≤ N*K^4 ∧ (value X r χ)⁻¹ ≤ N*K^4) := by
  obtain ⟨A,hA,ha⟩ := exists_nearHodge_bound r
  obtain ⟨B,hB,hb⟩ := exists_inverse_bound_of_gap r
  obtain ⟨N,hN⟩ := exists_nat_gt (1+4*A+B)
  have hpos : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith only [hN,hA,hB])
  refine ⟨N,hpos,?_⟩
  intro X χ hχ t K W hq ht
  obtain ⟨ρ,hρ,hr,hne,hE⟩ := ha X hχ
  refine ⟨hr,?_⟩
  by_cases hf : (range ρ).Finite
  · left
    intro a
    have hh := trace_le_of_finite (X := X) hf a
    rw [hρ.tr,Complex.norm_intCast] at hh
    exact_mod_cast hh
  right
  haveI := hρ.semi
  have hs : Arithmetic.TraceSeparates ρ := fun _ ha hz => Arithmetic.matrix_trace_separates ρ ha hz
  have he := W.compact_le_whole hne
  change Cut.compactEnergy X.cover ρ X.P t / 16 ≤ Cut.wholeEnergy X.cover ρ at he
  have hp : Positive X r χ := ⟨ρ,hρ,hne,by linarith only [W.energy_pos ρ χ hf hs hρ.tr,he]⟩
  refine ⟨hp,?_⟩
  rw [hp.energy_eq hρ]
  have hk : 1 ≤ K := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hq
  have hn : 0 ≤ K^4 := by positivity
  have hu : (X.P.card:ℝ)^2 ≤ K^4 := (pow_le_pow_left₀ (by positivity)
    (show (X.P.card:ℝ) ≤ K by linarith only [hq]) 2).trans (pow_le_pow_right₀ hk (by norm_num))
  constructor
  · linarith only [hE,mul_le_mul_of_nonneg_left hu hA.le,one_le_pow₀ hk (n := 4),
      mul_le_mul_of_nonneg_right (show 1+4*A ≤ (N:ℝ) by linarith only [hN,hB]) hn]
  have hh : Cut.compactEnergy X.cover ρ X.P t ≤ 16*Cut.wholeEnergy X.cover ρ := by linarith only [he]
  have hg := (W.energy_gap ρ χ hf hs hρ.tr).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh)
    (mul_nonneg (by positivity) (Cut.coefficient_nonneg _ W.scale)))
  exact (hb W.scale hg hq ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hN,hA]) hn)

end ZilberPink.Energy.Characters.Plane
