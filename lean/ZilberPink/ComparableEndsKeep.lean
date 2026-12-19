import ZilberPink.ADAEstimates
import ZilberPink.ACDStabilize

/-! # Projections modulo lower weights and discreteness of their integral images -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open WeightDescent Matrix Filter Set
open scoped Topology

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N) {j : ℤ} {v u : Vec r}

def keep (j : ℤ) : Vec r →L[ℂ] Vec r := (D.cutoff j).mulVecLin.toContinuousLinearMap

theorem keep_zero : D.keep j v = 0 ↔ v ∈ D.level j := Iff.rfl

theorem keep_eq : D.keep j v = D.keep j u ↔ v-u ∈ D.level j := by
  rw [← keep_zero,map_sub,sub_eq_zero]

theorem rest (j : ℤ) (v : Vec r) : v - D.keep j v ∈ D.level j := by
  refine (D.mem_level _ _).mpr fun s hs => ?_
  rw [map_sub]
  change D.B.coord s v - D.B.coord s ((D.cutoff j).mulVec v) = 0
  rw [cutoff,D.graded_coord,if_pos hs,one_mul,sub_self]

theorem keep_keep (j : ℤ) (v : Vec r) : D.keep j (D.keep j v) = D.keep j v :=
  (D.keep_eq.mpr (D.rest j v)).symm

theorem keep_mem_iff {S : Submodule ℂ (Vec r)} (h : D.level j ≤ S) : D.keep j v ∈ S ↔ v ∈ S := by
  have hu := h (D.rest j v)
  constructor
  · intro hv
    simpa only [sub_add_cancel] using S.add_mem hu hv
  intro hv
  simpa only [sub_sub_cancel] using S.sub_mem hv hu

theorem keep_star (hr : N.map (starRingEnd ℂ) = N) (j : ℤ) (v : Vec r) :
    D.keep j (star v) = star (D.keep j v) := by
  change (D.cutoff j).mulVec (star v) = star ((D.cutoff j).mulVec v)
  exact (star_action (D.graded_fixed (σ := starRingAut (R := ℂ)) hr (fun _ => by split <;> simp)) v).symm

theorem keep_constant {α : Type} {l : Ultrafilter α} (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    {f : α → Vec r} (hi : ∀ᶠ x in (l:Filter α), Integral (f x))
    {C : ℝ} (hb : ∀ᶠ x in (l:Filter α), ‖D.keep j (f x)‖ ≤ C) :
    ∃ v, ∀ᶠ x in (l:Filter α), D.keep j (f x) = v := by
  obtain ⟨a,ha,hI⟩ := D.integral_cutoff hr j
  let S := {v : Vec r | Integral v ∧ ‖v‖ ≤ ‖a‖ * C}
  have hs : S.Finite := MetricCompact.finite_integral_norm_le _
  letI := hs.to_subtype
  have he : ∀ᶠ x in (l:Filter α), ∃ v : S, a • D.keep j (f x) = v.val := by
    filter_upwards [hi,hb] with x hi hb
    refine ⟨⟨_,?_,?_⟩,rfl⟩
    · have hp := hI _ hi
      rwa [smul_mulVec] at hp
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  obtain ⟨v,hv⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨a⁻¹ • v.val,hv.mono fun _ hh => by rw [← hh,inv_smul_smul₀ ha]⟩

end
end ZilberPink.Coordinates.WeightEstimate.Chains
