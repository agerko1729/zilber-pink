import ZilberPink.AndreOort.Theorem
import ZilberPink.EllipticFactorFull
import ZilberPink.OrbitLoss.Surfaces

/-!
# Regular pullbacks with period defect at most one

In a Legendre power the period dimension of every irreducible input
equals its source dimension. After pullback, period defect therefore
measures the source defect of the image closure. No bound on the
dimension of a fiber of the regular map is needed.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates TriangleCusp ModelObj Factors
open private proper_all from ZilberPink.AndreOort.Theorem
noncomputable section

variable {k : ℕ} {B : ModelObj} {f : B.X → (power k).X} (hf : B.M.RegularInCharts (power k).M f)

local notation "ℒ" => Variation.pullback (WeightedVariation.V (TriangleCusp.joint k)) hf

theorem pullback_defect (Y : Subvariety B.X) :
    (ℒ).data.δ Y = (joint k).V.data.e (hf.imageClosure Y) := by
  unfold Data.δ
  rw [((joint k).V.pullback_ranks hf (power k).smooth Y).2,
    (joint k).V.pullback_period hf (power k).smooth Y,Variation.source_defect_sdim]
  have h₁ := standard_power_period_bound origin k (hf.imageClosure Y)
  rw [origin_dimension,zero_add] at h₁
  exact congrArg (_ - ·) (le_antisymm ((joint k).V.period_le_sdim _) h₁)

theorem pullback_defect_le_one {Y : Subvariety B.X} (hd : (k : ℤ) ≤ sdim (hf.imageClosure Y) + 1) :
    (ℒ).data.δ Y ≤ 1 := by
  rw [pullback_defect,Variation.source_defect_sdim]
  have ha := ((joint k).V.domain_mono (le_whole (hf.imageClosure Y))).trans_eq (standard_power_domain origin k)
  omega

/-- Record only the distinction between zero and positive period defect.
All strict drops of this truncated defect come from ambient specials. -/
private theorem pullback_drops : NonDenseDrops (fun Y => min 1 ((ℒ).data.δ Y)) := by
  intro Y
  have ha (Z) : 0 ≤ (ℒ).data.δ Z := (pullback_defect hf Z).symm ▸ nonneg (hf.imageClosure Z)
  by_cases he : (ℒ).data.δ Y = 0
  · refine ⟨∅,isClosed_empty,empty_ssubset.mpr Y.isIrreducible.nonempty,fun Z _ hz => ?_⟩
    have := ha Z
    change min 1 ((ℒ).data.δ Z) < min 1 ((ℒ).data.δ Y) at hz
    omega
  have hp := lt_of_le_of_ne (ha Y) (Ne.symm he)
  rw [pullback_defect] at hp
  obtain ⟨D,hD,hn,hb⟩ := proper_all hp
  have ht : ¬ (Y : Set B.X) ⊆ f ⁻¹' D := fun hu => hn (closure_minimal (image_subset_iff.mpr hu) hD)
  refine ⟨(Y : Set B.X) ∩ f ⁻¹' D,Y.isClosed.inter (hD.preimage hf.continuous),
    lt_of_le_of_ne inter_subset_left (fun e => ht (e.ge.trans inter_subset_right)),fun Z hz hd => ?_⟩
  have h₀ : (ℒ).data.δ Z = 0 := by
    have := ha Z
    change min 1 ((ℒ).data.δ Z) < min 1 ((ℒ).data.δ Y) at hd
    omega
  rw [pullback_defect] at h₀
  exact fun x hx => ⟨hz hx,hb _ (closure_mono (image_mono hz)) trivial h₀ (subset_closure ⟨x,hx,rfl⟩)⟩

theorem period_optima_pullback {Y : Subvariety B.X} (hd : (ℒ).data.δ Y ≤ 1) :
    (optima (ℒ).data.δ (inside (Y : Set B.X))).Finite := by
  letI := B.M.noetherian
  refine ((pullback_drops hf).finite_optima _ Y.isClosed).subset fun Z hz => ⟨hz.1,fun W hw hs => ?_⟩
  have ht := hz.2 Y Subset.rfl (hs.trans_le (show W ≤ Y from hw))
  have hu := hz.2 W hw hs
  change min 1 ((ℒ).data.δ Z) < min 1 ((ℒ).data.δ W)
  omega

theorem numerical_pullback (hd : (ℒ).data.δ (whole B.X) ≤ 1) :
    FiniteLocus (ℒ).data.numerical := by
  apply finiteLocus_of_finite_max B.smooth.1
  refine (period_optima_pullback hf hd).subset fun Z hz => ⟨subset_univ _,fun W _ hs => ?_⟩
  have hb := (ℒ).data_bounds B.smooth
  obtain ⟨C,hc,hle,he⟩ := Data.exists_special hb W
  have ha := hb.domain_eq hle he.symm
  have hp := hb.period_mono hle
  have ht : (ℒ).data.δ (whole B.X) ≤ (ℒ).data.δ C :=
    le_of_not_gt fun hu => hz.2 C ⟨hc,hu⟩ (hs.trans_le hle)
  exact hz.1.2.trans_le (ht.trans (sub_le_sub ha.ge hp))

variable {z : B.X} {Γ : Subgroup (RationalChange (joint k).r)}
    (hg : ((joint k).V.pullback hf).monodromyGroup z ≤ Γ)
    (hl : ((joint k).V.pullback hf).DomainLevel B.smooth z Γ)
    (hp : IsProperMap (((joint k).V.pullback hf).hodgePeriodMap hg B.smooth))
include hl hp

/-- The singularity condition concerns the actual image in the chosen
period quotient. Smoothness of the image in the parameter power alone
does not impose this condition. -/
theorem bku_pullback (hd : (ℒ).data.δ (whole B.X) ≤ 1)
    (hs : ∀ Y ∈ maximalMembers (inside ((ℒ).chosenPeriodMap hg ⁻¹' (ℒ).hodgeSingular hg)),
      (ℒ).data.p Y = 0) :
    FiniteLocus (BKU.atypical ℒ hg) ∧ ZilberPink.locus (BKU.atypical ℒ hg) ≠ univ := by
  have ha := (ℒ).domainGeometry B.smooth hg hl
  have hc := ((ℒ).conclusion_iff_numerical_of_flat_components B.smooth ha.2.1 hs).mpr
    (numerical_pullback hf hd)
  rw [BKU.atypical_eq ℒ hg B.smooth hl hp,(ℒ).atypicalBySheaf_eq,(ℒ).atypicalByDimension_eq B.smooth hg hl]
  exact (((ℒ).chosenConclusion_iff hg B.smooth).mpr
    ⟨((ℒ).imageLocusConclusion_iff_smooth B.smooth z _).mpr hc,ha.2.2⟩).2

theorem bku_finite_singular (hd : (ℒ).data.δ (whole B.X) ≤ 1)
    (hs : ((ℒ).hodgeSingular hg).Finite) :
    FiniteLocus (BKU.atypical ℒ hg) ∧ ZilberPink.locus (BKU.atypical ℒ hg) ≠ univ :=
  bku_pullback hf hg hl hp hd (fun _ hY => BKU.period_zero_of_finite_singular (B := B) hg hl hs hY.1)

end
end ZilberPink.Legendre.HeckeExcess
