import ZilberPink.MarkingBracket
import ZilberPink.RationalLieCore

/-!
# The rational part of the differential image (§8.1)

Lift integral matrices in the image to local vector fields.
The rational core is spanned by such matrices. Its commutators
stay in the core. The argument imposes no Lie algebra condition
on the full complex differential image.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ} (Ψ : Vec d → Mat r)

/-- Values admitting a differentiable local lifting field. -/
noncomputable def liftedValues : Submodule ℂ (Mat r) where
  carrier := {A | ∃ V, LiftsMatrix Ψ V A}
  zero_mem' := by
    refine ⟨fun _ => 0, differentiableAt_const _, ?_⟩
    exact Eventually.of_forall (by simp)
  add_mem' := by
    rintro A B ⟨V, hV⟩ ⟨W, hW⟩
    refine ⟨fun x => V x + W x, hV.differentiable.add hW.differentiable, ?_⟩
    filter_upwards [hV.lift, hW.lift] with x hv hw i j
    simp only [map_add, hv, hw, mul_add, Matrix.add_apply]
  smul_mem' := by
    rintro a A ⟨V, hV⟩
    refine ⟨fun x => a • V x, hV.differentiable.const_smul a, ?_⟩
    filter_upwards [hV.lift] with x hv i j
    simp only [map_smul, hv, mul_smul_comm, Matrix.smul_apply]

variable {Ψ}

theorem rationalCore_le_lifted
    (h : ∀ A ∈ (tangentMap Ψ).range, FixedSpan.Integral A → ∃ V, LiftsMatrix Ψ V A) :
    rationalCore (tangentMap Ψ).range ≤ liftedValues Ψ := by
  obtain ⟨_, b, _, he, hi⟩ := FixedSpan.integral_basis _ (map_mem_rationalCore (tangentMap Ψ).range)
  rw [← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h (b i) (rationalCore_le _ (he ▸ Submodule.subset_span (Set.mem_range_self i))) (hi i)

theorem rationalCore_bracket_of_lifts
    (h₀ : Ψ 0 = 1) (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (h : ∀ A ∈ (tangentMap Ψ).range, FixedSpan.Integral A → ∃ V, LiftsMatrix Ψ V A) :
    ∀ A ∈ rationalCore (tangentMap Ψ).range, ∀ B ∈ rationalCore (tangentMap Ψ).range,
      A * B - B * A ∈ rationalCore (tangentMap Ψ).range := by
  intro A hA B hB σ
  obtain ⟨V, hV⟩ := rationalCore_le_lifted h (map_mem_rationalCore _ σ A hA)
  obtain ⟨W, hW⟩ := rationalCore_le_lifted h (map_mem_rationalCore _ σ B hB)
  change σ.mapMatrix (A * B - B * A) ∈ (tangentMap Ψ).range
  rw [map_sub, map_mul, map_mul]
  exact ⟨VectorField.lieBracket ℂ V W 0, tangent_bracket_of_lifts h₀ ha hV hW⟩

end ZilberPink.Coordinates
