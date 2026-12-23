import ZilberPink.GOCompactExtension
import ZilberPink.MONormal
import ZilberPink.MOSmall

/-!
# Small monodromy with an extension across the boundary
-/

/-!
## Algebraic monodromy of an open restriction

Both the generic group and the full monodromy subgroup
are unchanged. Normalization on the compact extension
therefore gives normalization on the open base.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (he : V.HasCompactExtension)

include hs he

theorem normalMonodromy_of_extension (z : X) : V.NormalMonodromy z := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  unfold NormalMonodromy algebraicMonodromy
  rw [W.pullback_monodromyGroup_eq hf ht ho hi z,
    W.pullback_genericGroup hf ht hs (hf.denseRange_of_points (hf.denseRange_onPoints ho)) z]
  exact W.normalMonodromy_compact ht (f z) hk

end ZilberPink.Coordinates.Variation

/-! ## Application to an extended variation -/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (he : V.HasCompactExtension)
    {z : X} {Γ : Subgroup (RationalChange r)}

include he in
theorem domainConclusion_extension_of_small_monodromy (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hd : V.monodromyDimension z ≤ 3) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have ha : V.OrbitSpreadLE univ 1 := by
    obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
    have hh : (W.pullback hf).algebraicMonodromy z = W.algebraicMonodromy (f z) := by
      rw [algebraicMonodromy, W.pullback_monodromyGroup_eq hf ht ho hi z]
      rfl
    have ht' : lieSpace ((W.pullback hf).rational_algebraicMonodromy z) =
        lieSpace (W.rational_algebraicMonodromy (f z)) := by
      apply SetLike.coe_injective
      exact congrArg lie hh
    rw [monodromyDimension, ht'] at hd
    obtain ⟨D⟩ := W.exists_monodromySplit_compact ht (f z) hk
    have ha := D.spread (D.moving.variation.domain_le_one_low_rank (D.rank_eq.le.trans hd) (whole T))
    exact fun x _ y _ => ha (f x) (mem_univ _) (f y) (mem_univ _)
  have hf := V.finiteOptima_of_orbitSpread ha
  refine ⟨hf, ?_, V.domainConclusion_of_extension hs he hΓ hl hf⟩
  rw [V.chosenImageNumerical_eq, V.imageNumerical_empty_of_spread hs ha]

end ZilberPink.Coordinates.Variation
