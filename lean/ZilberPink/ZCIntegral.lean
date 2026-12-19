import ZilberPink.ZCPatch
import ZilberPink.ZCDensity

/-!
# Finite energy on a smaller end after patching
-/

namespace ZilberPink.Energy.Hermitian

open Set MeasureTheory

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (U W : Set ℂ)

def Patchable : Prop :=
  IsOpen W ∧ X.base ⊆ U ∪ W ∧ ∀ M : FlatMetric X ρ, ∃ N : FlatMetric X ρ,
    EqOn M.baseDensity N.baseDensity (X.base \ U) ∧ IntegrableOn N.baseDensity (X.base \ W)

variable {X ρ U W} {c : ℂ}

theorem EndSheets.patchable (D : EndSheets X c U) (hd : RightDeck X) (hc : c ∉ U)
    (P : Peripheral (ρ D.a)) (hw : IsOpen W) (he : X.base ⊆ U ∪ W) : Patchable X ρ U W := by
  have hu := D.cover ▸ D.S.open_region.union D.T.open_region
  obtain ⟨f⟩ := exists_endCut hu hw he
  let L := D.field P hd hc
  refine ⟨hw, he, fun M => ⟨M.patch L f, ?_, ?_⟩⟩
  · intro z hz
    obtain ⟨p, hp⟩ := X.onto ⟨z, hz.1⟩
    have hk : X.z p = z := congrArg Subtype.val hp
    rw [← hk]
    exact (M.patch_density_off L f (hk.symm ▸ hz.2)).symm
  let N := M.patch L f
  have hm := X.open_base.measurableSet.diff hw.measurableSet
  obtain ⟨C, _, hh⟩ := D.form_density P hc
  refine ((integrable_endBound c).const_mul C).integrableOn.mono'
    ((N.continuousOn_density.mono diff_subset).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  obtain ⟨p, hp⟩ := X.onto ⟨z, hz.1⟩
  have hk : X.z p = z := congrArg Subtype.val hp
  have hp' : X.z p ∈ U := hk.symm ▸ (he hz.1).resolve_right hz.2
  change ‖N.baseDensity z‖ ≤ C * endBound c z
  rw [Real.norm_of_nonneg (N.baseDensity_nonneg _), ← hk]
  exact (M.patch_density_on L f (hk.symm ▸ hz.2)).le.trans (hh p hp')

end ZilberPink.Energy.Hermitian
