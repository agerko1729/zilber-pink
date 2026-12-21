import ZilberPink.BKUSymmetryNormalizer
import ZilberPink.FlagOrbitDerivative
import ZilberPink.LieNormalizer
import ZilberPink.NormalizingDirections

/-!
# A monodromy-invariant space containing the grading

Such a space contains representatives modulo the parabolic of all Lie
directions, even if the space itself has no rational structure and is
not a Lie algebra.
-/

namespace ZilberPink.Coordinates

open Filter Set Matrix
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B A : Mat r}
    {G : Set (Mat r)} {U : Submodule ℂ (Mat r)}

theorem filtered_rank_le_one_of_line (hB : B.det ≠ 0)
    (h : ∀ T ∈ U, ∃ c : ℂ, T - c • A ∈ parabolicSpace a B) :
    Filtered.rank (parabolicSpace a B) U ≤ 1 := by
  let f := lowerCoordinates a B
  have hh : U.map f ≤ Submodule.span ℂ {f A} := by
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨c,hc⟩ := h X hX
    have he := (lowerCoordinates_eq_zero_iff a B _ (isUnit_iff_ne_zero.mpr hB)).mpr hc
    change f (X - c • A) = 0 at he
    rw [map_sub,map_smul,sub_eq_zero] at he
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  have hd := Submodule.finrank_mono hh
  rw [rank_eq_finrank_lowerCoordinates a hB]
  change (Module.finrank ℂ (U.map f) : ℤ) ≤ 1
  by_cases hz : f A = 0
  · rw [hz,Submodule.span_zero_singleton,finrank_bot] at hd
    omega
  rw [finrank_span_singleton hz] at hd
  omega

theorem commutator_mem_of_normalizes (hg : G ⊆ normalizer U) {X T : Mat r}
    (hX : X ∈ lie G) (hT : T ∈ U) : X * T - T * X ∈ U := by
  obtain ⟨f,h₀,hf,hd⟩ := hX
  exact commutator_mem_of_lie_normalizer ⟨f,h₀,hf.mono fun _ h => hg h,hd⟩ hT

theorem filtered_rank_le_of_normalizes_grading (hG : RationalGroup G) (hB : B.det ≠ 0)
    (hg : grade w a B ∈ lieSpace hG) (hS : G ⊆ normalizer U) (hu : grade w a B ∈ U) :
    Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ Filtered.rank (parabolicSpace a B) U := by
  have hm : (lieSpace hG).map (lowerCoordinates a B) ≤ U.map (lowerCoordinates a B) := by
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨T,hT,hp⟩ := GradeProjection.exists_of_normalizes hB hu
      (fun _ h => commutator_mem_of_normalizes hS hg h) (fun _ h => commutator_mem_of_normalizes hS hX h)
    have hh := (lowerCoordinates_eq_zero_iff a B _ (isUnit_iff_ne_zero.mpr hB)).mpr hp
    rw [map_sub,sub_eq_zero] at hh
    exact ⟨T,hT,hh.symm⟩
  rw [rank_eq_finrank_lowerCoordinates a hB,rank_eq_finrank_lowerCoordinates a hB]
  exact_mod_cast Submodule.finrank_mono hm

end
end ZilberPink.Coordinates
