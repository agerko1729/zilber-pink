import ZilberPink.IntrinsicDetector
import ZilberPink.ArcResolutionDone
import ZilberPink.SmoothSpecial

/-!
# Finiteness at bounded intrinsic Hodge height on arbitrary smooth bases
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (V) (hs : M.Smooth)
include hs

theorem finite_special_height (H : ℕ) :
    {Z ∈ V.data.special | V.intrinsicHeight Z ≤ H}.Finite := by
  obtain ⟨C,hC⟩ := V.intrinsic_detector
  apply (V.finite_small_special_smooth hs (V.closedTransported hs) (C * H^2)
    (fun m _ k _ => V.finite_boundedOrbits ((V.tensorVariation m k).hasBoundedComponents hs rfl) _)).subset
  exact fun _ h => ⟨h.1,hC _ _ h.2⟩

/-- An optimum may fail to be special in the ambient base. Enlarge
it to a special subvariety of equal height and take components. -/
theorem finite_optima_height {A : Set X} (hA : IsClosed A) (H : ℕ) :
    {Z ∈ optima V.data.e (inside A) | V.intrinsicHeight Z ≤ H}.Finite := by
  letI := M.noetherian
  let U := {Y ∈ V.data.special | V.intrinsicHeight Y ≤ H}
  have hf : (⋃ Y ∈ U, maximalMembers (inside (A ∩ (Y : Set X)))).Finite :=
    (V.finite_special_height hs H).biUnion fun Y _ => finite_maximalMembers_inside (hA.inter Y.isClosed)
  apply hf.subset
  rintro Z ⟨hz,hH⟩
  obtain ⟨Y,hy,hle,hg⟩ := V.exists_special_above hs.1 Z
  have he := V.intrinsicHeight_eq_of_group hs hle hg.symm
  exact mem_iUnion₂.mpr ⟨Y,⟨hy,he.ge.trans hH⟩,V.optimum_maximal_of_group_eq_smooth hs hz hle hg.symm⟩

theorem finite_optima_iff_height {A : Set X} (hA : IsClosed A) :
    (optima V.data.e (inside A)).Finite ↔
      ∃ H : ℕ, ∀ Z ∈ optima V.data.e (inside A), V.intrinsicHeight Z ≤ H := by
  constructor
  · intro hf
    obtain ⟨H,hH⟩ := (hf.image V.intrinsicHeight).bddAbove
    exact ⟨H,fun _ h => hH (mem_image_of_mem _ h)⟩
  rintro ⟨H,hH⟩
  exact (V.finite_optima_height hs hA H).subset fun _ h => ⟨h,hH _ h⟩

end
end ZilberPink.Coordinates.Variation
