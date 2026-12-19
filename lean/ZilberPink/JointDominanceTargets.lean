import ZilberPink.JointDominanceSolvable
import ZilberPink.JointDominanceCurves
import ZilberPink.JointDominanceDetection

/-!
# More targets for Hodge realization

A regular map with virtually solvable loop kernel
transfers the target property to its source. Examples
include covers of products of curves. The auxiliary
curves and maps can have arbitrary complex coefficients.
-/

namespace ZilberPink.Coordinates

open ProjectiveModel Function
noncomputable section

variable {A B C : ModelObj} {f : A.X → B.X} {g : B.X → C.X}
    (hf : A.M.RegularInCharts B.M f) (hg : B.M.RegularInCharts C.M g)

theorem ProjectiveModel.RegularInCharts.ker_comp_loops (z : A.X) :
    ((hg.comp hf).loops z).ker = (hg.loops (f z)).ker.comap (hf.loops z) := by
  have h : (hg.comp hf).loops z = (hg.loops (f z)).comp (hf.loops z) :=
    PathCover.loops_comp hg.onPoints hf.onPoints _
  rw [h]
  rfl

theorem Variation.kernelLie_comp_solvable {r : ℕ} (V : Variation A.M r) (z : A.X)
    (T : Subgroup (B.M.Loops (f z))) [IsSolvable T] (ht : T ≤ (hg.loops (f z)).ker)
    (hi : T.relIndex (hg.loops (f z)).ker ≠ 0) :
    V.kernelLie z (hg.comp hf) = V.kernelLie z hf := by
  unfold kernelLie
  rw [hf.ker_comp_loops hg z,V.subgroupLie_comap_solvable z _ T ht hi]

namespace ModelObj.HasHodgeLifts

variable (h : C.HasHodgeLifts)

include h in
theorem of_solvable_kernel (hk : ∀ y, ∃ T : Subgroup (B.M.Loops y),
    IsSolvable T ∧ T ≤ (hg.loops y).ker ∧ T.relIndex (hg.loops y).ker ≠ 0) : B.HasHodgeLifts := by
  intro S p hp r V z D hD
  obtain ⟨T,hT,ht,hi⟩ := hk (p z)
  letI := hT
  have hh : V.FiniteKernelImage (hg.comp hp) z := by
    rw [V.finiteKernelImage_iff_kernelLie,V.kernelLie_comp_solvable hp hg z T ht hi]
    exact (V.finiteKernelImage_iff_kernelLie z hp).mp hD
  obtain ⟨W,hw⟩ := h (hg.comp hp) D hh
  exact ⟨WeightedVariation.pullback hg W,hw⟩

include h in
theorem of_injective (hi : ∀ y, Injective (hg.loops y)) : B.HasHodgeLifts := by
  apply h.of_solvable_kernel hg
  intro y
  have hb : (hg.loops y).ker = ⊥ := by
    refine bot_unique fun t ht => ?_
    exact hi y (ht.trans (map_one _).symm)
  rw [hb]
  exact ⟨⊥,inferInstance,le_rfl,by simp⟩

include h in
theorem of_cover (hc : IsCoveringMap hg.onPoints) : B.HasHodgeLifts :=
  h.of_injective hg fun y => PathCover.loops_injective_cover hc (B.M.point y)

end ModelObj.HasHodgeLifts
end
end ZilberPink.Coordinates
