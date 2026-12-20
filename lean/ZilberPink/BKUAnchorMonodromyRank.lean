import ZilberPink.JointDominanceIdeal
import ZilberPink.MAInvariant
import ZilberPink.SMChosen
import ZilberPink.SpreadExact

/-!
# Generic orbit rank and normal images of loops

If the image on fundamental groups is normal, the generic Hodge
group on the target normalizes the algebraic monodromy Lie algebra
of the pullback. Both groups use the marking at the image point.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem domain_eq_generic_rank (z : B.X) :
    V.data.a (whole B.X) = Filtered.rank (parabolicSpace V.label (V.H z z))
      (lieSpace (V.rational_genericGroup B.smooth z)) := by
  let W := V.based B.smooth z
  obtain ⟨y, _, hy⟩ := (W.domain_isGreatest (whole B.X)).1
  have he : W.pointOrbitRank y = V.data.a (whole B.X) := by
    rw [← V.based_data B.smooth z]
    exact hy
  have hG := V.rational_genericGroup B.smooth z
  obtain ⟨_, T, hT, hstep⟩ := V.based_in_orbit B.smooth z (W.covers y)
  have hr : Filtered.rank (parabolicSpace V.label (W.H y y)) (lieSpace hG) =
      Filtered.rank (parabolicSpace V.label (V.H z z)) (lieSpace hG) := by
    rw [parabolicSpace_eq_of_step_eq hstep, hG.rank_mul _ (V.polarized _ _ (V.covers z)).basis
      (realIdentityGroup_subset hT)]
  rw [← hr]
  refine le_antisymm ?_ (V.based_group_rank_le B.smooth z y)
  rw [← he]
  exact Filtered.rank_mono _ (lieSpace_mono (W.markedGroup_rational (W.covers y)) hG
    (V.based_markedGroup B.smooth z y))

variable {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (y : A.X)

theorem map_loopChange_range :
    (hf.loops y).range.map (V.loopChange (f y)) = (V.pullback hf).monodromyGroup y := by
  ext t
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact ⟨γ, V.pullback_transportChange hf γ⟩
  rintro ⟨γ, rfl⟩
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  exact ⟨hf.loops y g, ⟨g, rfl⟩, (V.pullback_transportChange hf γ).symm⟩

theorem genericGroup_normalizes_of_normal_range (hn : (hf.loops y).range.Normal) :
    V.genericGroup (f y) ⊆ normalizer (lieSpace ((V.pullback hf).rational_algebraicMonodromy y)) := by
  letI := hn
  obtain ⟨_, E, hE, ⟨D⟩⟩ := V.exists_subgroupSubsystem (f y) (hf.loops y).range
  have h := D.based_genericGroup_le_normalizer hE
  have he : V.subgroupLie (f y) (hf.loops y).range = lieSpace ((V.pullback hf).rational_algebraicMonodromy y) :=
    congrArg (fun Γ : Subgroup (RationalChange r) => lieSpace (rational_matrixClosure Γ))
      (V.map_loopChange_range hf y)
  rwa [he] at h

end
end ZilberPink.Coordinates.Variation
