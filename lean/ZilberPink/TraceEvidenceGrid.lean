import ZilberPink.TraceEvidenceDefect
import ZilberPink.TraceEvidenceSheet

/-!
# First-order errors integrated over lifts of a finite network
-/

/-!
## The cost of an ordinary segment only depends on its fundamental frame
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Track

variable {a b : ℂ}

def mass (H : Track A B a b) : ℝ := ∫ t in (0:ℝ)..1, ‖H.err t‖

theorem mass_nonneg (H : Track A B a b) : 0 ≤ H.mass :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

theorem estimate (hu : ∀ t ∈ Icc (0:ℝ) 1, Fundamental A U (path a b t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℂ → Mat r) (H : Track A B a b),
      (∀ s ∈ Icc (0:ℝ) 1, ContinuousAt B (path a b s)) →
      ‖pull (U b) (H.value 1) - pull (U a) (H.value 0) - moment U B a b‖ ≤ K * H.mass := by
  let f := fun s : ℝ => ‖(U (path a b s))⁻¹‖ * ‖U (path a b s)‖
  have hf : ContinuousOn f (Icc 0 1) :=
    ((inverse_continuous hu).norm.mul (frame_continuous hu).norm).mono Icc_subset_uIcc
  obtain ⟨D,hd⟩ := isCompact_Icc.bddAbove_image hf
  let K := max 1 D
  refine ⟨K,zero_lt_one.trans_le (le_max_left _ _),fun B H hb => ?_⟩
  rw [H.defect hu hb,mass,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (H.error_integrable hu).norm (H.integrable.norm.const_mul K) ?_)
  intro t ht
  let M := U (path a b t)
  have hk : ‖M⁻¹‖ * ‖M‖ ≤ K := (hd ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  calc
    ‖M⁻¹ * H.err t * M‖ ≤ (‖M⁻¹‖ * ‖H.err t‖) * ‖M‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖M⁻¹‖ * ‖M‖) * ‖H.err t‖ := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

end Track
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

/-! ## From small errors to a solution -/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Net

variable {x : punctured P} (N : Net P A x)

def segment (e : N.Edge) : ℝ → ℂ := path (N.loc (N.source e)) (N.loc (N.target e))

theorem segment_mem (e : N.Edge) (t : ℝ) (ht : t ∈ Icc 0 1) :
    N.segment e t ∈ (N.node e).val.disk :=
  path_mem (convex_ball _ _) (N.node e).val.mem (N.target_mem e) ht

theorem segment_avoids (e : N.Edge) (t : ℝ) (ht : t ∈ Icc 0 1) : N.segment e t ∉ P :=
  (N.node e).val.avoids (N.segment_mem e t ht)

structure Grid (B : ℂ → Mat r) extends N.Samples where
  curve : (e : N.Edge) → Fin m → Track A B (N.loc (N.source e)) (N.loc (N.target e))
  start : ∀ e i, (curve e i).value 0 = value (N.source e) i
  finish : ∀ e i, (curve e i).value 1 = value (N.target e) (perm e i)

def Grid.mass {N : Net P A x} (G : N.Grid B) (e : N.Edge) :=
  (G.m : ℝ)⁻¹ * ∑ i, (G.curve e i).mass

theorem edge_estimate (e : N.Edge) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℂ → Mat r) (G : N.Grid B), AnalyticOnNhd ℂ B (punctured P) →
      ‖G.toSamples.bias B e‖ ≤ K * G.mass e := by
  have hu (t : ℝ) (ht : t ∈ Icc 0 1) := (N.node e).val.fund _ (N.segment_mem e t ht)
  obtain ⟨K,hK,he⟩ := Track.estimate hu
  refine ⟨K,hK,fun B G hB => (G.toSamples.bias_le B e).trans ?_⟩
  rw [Grid.mass,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := he B (G.curve e i) (fun s hs => (hB _ (N.segment_avoids e s hs)).continuousAt)
  rw [G.start,G.finish] at hh
  exact hh

theorem uniform_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℂ → Mat r) (G : N.Grid B), AnalyticOnNhd ℂ B (punctured P) →
      ∀ e, ‖G.toSamples.bias B e‖ ≤ K * G.mass e := by
  classical
  choose f hf he using N.edge_estimate
  obtain ⟨K,hK⟩ := (finite_range f).bddAbove
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),fun B G hB e => (he e B G hB).trans ?_⟩
  apply mul_le_mul_of_nonneg_right ((hK ⟨e,rfl⟩).trans (le_max_right _ _))
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Track.mass_nonneg _)

def SmallErrors (B : ℂ → Mat r) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : N.Grid B, ∀ e, G.mass e < ε

theorem approximates_of_smallErrors (hb : AnalyticOnNhd ℂ B (punctured P)) (h : N.SmallErrors B) :
    N.Approximates B := by
  obtain ⟨K,hK,he⟩ := N.uniform_estimate
  intro ε hε
  obtain ⟨G,hg⟩ := h (ε/K) (div_pos hε hK)
  refine ⟨G.toSamples,fun e => (he _ G hb e).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hK).mp (hg e)

theorem solution_of_smallErrors (ha : AnalyticOnNhd ℂ A (punctured P))
    (hb : AnalyticOnNhd ℂ B (punctured P)) (h : N.SmallErrors B) : ∃ F, Solution P A B F :=
  (N.solution_iff_approximates ha hb).mpr (N.approximates_of_smallErrors hb h)

end Net
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
