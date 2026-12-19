import ZilberPink.YHBase

/-!
# A constant metric for a finite image
-/

namespace ZilberPink.Energy.Hermitian

open Matrix Set
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r}

theorem invariant_form (hf : (range ρ).Finite) :
    ∃ H : Mat r, H.PosDef ∧ ∀ a, pull (ρ a) H = H := by
  classical
  let s := hf.toFinset
  have h (A : Mat r) : A ∈ s ↔ A ∈ range ρ := hf.mem_toFinset
  have hmul (a : F) (A : Mat r) (ha : A ∈ s) : A * ρ a ∈ s := by
    obtain ⟨b, rfl⟩ := (h _).mp ha
    exact (h _).mpr ⟨b * a, map_mul ρ b a⟩
  have he (a : F) (A : Mat r) : A * ρ a * ρ a⁻¹ = A := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine ⟨∑ B ∈ s, Bᴴ * B, Matrix.posDef_sum ⟨ρ 1, (h _).mpr (mem_range_self 1)⟩ ?_, ?_⟩
  · intro B hb
    obtain ⟨b, rfl⟩ := (h _).mp hb
    exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Group.isUnit b).map ρ))
  intro a
  rw [map_sum]
  refine Finset.sum_bij (fun B _ => B * ρ a) (hmul a) ?_ ?_ (fun B _ => pull_gram _ _)
  · intro B _ C _ hh
    exact (he a B).symm.trans ((congrArg (· * ρ a⁻¹) hh).trans (he a C))
  intro B hb
  exact ⟨B * ρ a⁻¹, hmul _ _ hb, by simpa only [inv_inv] using he a⁻¹ B⟩

theorem exists_zero_density (hf : (range ρ).Finite) : ∃ M : FlatMetric X ρ, M.baseDensity = 0 := by
  obtain ⟨H, hp, h⟩ := invariant_form hf
  let M : FlatMetric X ρ :=
    { value := fun _ => H
      localForm := fun _ _ => H
      pos := fun _ => hp
      agrees := fun _ => Filter.Eventually.of_forall fun _ => rfl
      smooth := fun _ => contDiffAt_const
      equivariant := fun a _ => (h a).symm }
  refine ⟨M, funext fun z => ?_⟩
  by_cases hz : ∃ p, X.z p = z
  · obtain ⟨p, rfl⟩ := hz
    rw [M.baseDensity_eq]
    change density (fun _ => H) (X.z p) = 0
    simp [density, cartanSq]
  simp only [FlatMetric.baseDensity, dif_neg hz, Pi.zero_apply]

end ZilberPink.Energy.Hermitian
