import ZilberPink.ACXGrowth

/-!
# Simple poles, including the logarithmic pole at infinity

A finite sum of constant residues divided by the linear
factors at the punctures satisfies the required bounds.
-/

namespace ZilberPink.Fuchsian

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Finset ℂ}

structure LogCoefficients (P : Finset ℂ) (A : ℂ → E) : Prop where
  finite : ∀ p ∈ P, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖z-p‖ * ‖A z‖ ≤ C
  infinite : ∃ C R : ℝ, ∀ z, R ≤ ‖z‖ → ‖z‖ * ‖A z‖ ≤ C

namespace LogCoefficients

omit [NormedSpace ℂ E] in
theorem add {A B : ℂ → E} (ha : LogCoefficients P A) (hb : LogCoefficients P B) :
    LogCoefficients P (fun z => A z + B z) := by
  have hl (z : ℂ) (t : ℝ) (ht : 0 ≤ t) : t * ‖A z + B z‖ ≤ t * ‖A z‖ + t * ‖B z‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ht
  constructor
  · intro p hp
    obtain ⟨C,hC⟩ := ha.finite p hp
    obtain ⟨D,hD⟩ := hb.finite p hp
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with z h k
    exact (hl z _ (norm_nonneg _)).trans (add_le_add h k)
  obtain ⟨C,R,hC⟩ := ha.infinite
  obtain ⟨D,S,hD⟩ := hb.infinite
  exact ⟨C+D,max R S,fun z hz => (hl z _ (norm_nonneg _)).trans
    (add_le_add (hC z ((le_max_left _ _).trans hz)) (hD z ((le_max_right _ _).trans hz)))⟩

theorem pole (a : ℂ) (v : E) : LogCoefficients P (fun z => (z-a)⁻¹ • v) := by
  constructor
  · intro p _
    by_cases h : p = a
    · subst p
      refine ⟨‖v‖,?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [norm_smul,norm_inv,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),one_mul]
    let g := fun z => ‖z-p‖ * ‖(z-a)⁻¹ • v‖
    have hg : ContinuousAt g p := (continuousAt_id.sub continuousAt_const).norm.mul
      (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h)).smul continuousAt_const).norm
    exact ⟨g p + 1,((hg.eventually_lt_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds).mono
      (fun _ he => he.le)⟩
  refine ⟨2*‖v‖,2*‖a‖+1,fun z hz => ?_⟩
  have hb : ‖z‖ ≤ ‖z-a‖ + ‖a‖ := by simpa only [sub_add_cancel] using norm_add_le (z-a) a
  have hp : 0 < ‖z-a‖ := by linarith [norm_nonneg a]
  change ‖z‖ * ‖(z-a)⁻¹ • v‖ ≤ _
  rw [norm_smul,norm_inv,← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (norm_nonneg _)

end LogCoefficients

noncomputable def residues (P : Finset ℂ) (A : ℂ → E) (z : ℂ) : E :=
  ∑ p ∈ P, (z-p)⁻¹ • A p

theorem logCoefficients_residues (P : Finset ℂ) (A : ℂ → E) : LogCoefficients P (residues P A) := by
  classical
  suffices ∀ T : Finset ℂ, LogCoefficients P (residues T A) from this P
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => ⟨0,by simp [residues]⟩,0,0,by simp [residues]⟩
  | @insert a T ha ih =>
    have he : residues (insert a T) A = fun z => (z-a)⁻¹ • A a + residues T A z :=
      funext fun _ => Finset.sum_insert ha
    rw [he]
    exact (LogCoefficients.pole a (A a)).add ih

end ZilberPink.Fuchsian
