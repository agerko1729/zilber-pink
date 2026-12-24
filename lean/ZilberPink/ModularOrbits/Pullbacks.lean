import ZilberPink.AndreOort.Pullbacks
import ZilberPink.ModularOrbits.Theorem

/-!
# Period optima for a regular map to a product of Legendre lines

The dimension bound concerns the varying coordinates of the image
closure. No bound on fiber dimension is needed. For the BKU locus
we also impose properness and a condition on the singularities of
the period image in the chosen quotient.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates TriangleCusp ModelObj Factors
noncomputable section
variable {k l : ℕ} {B : ModelObj} {f : B.X → (power k).X} (hf : B.M.RegularInCharts (power k).M f)
  {a : (power l).X} {A : Set B.X} {Y : Subvariety B.X}

local notation "ℒ" => Variation.pullback (WeightedVariation.V (TriangleCusp.joint k)) hf

/-- In particular, codimension at most one after deleting the constant
coordinates suffices for the image bound. -/
theorem movingDefect_le_one {T : Subvariety (power k).X}
    (hd : (Nat.card ↥(frozen T)ᶜ : ℤ) ≤ sdim T + 1) : movingDefect T ≤ 1 := by
  rw [movingDefect,Variation.source_defect_sdim,moving_dim]
  have ha := ((joint (Nat.card ↥(frozen T)ᶜ)).V.domain_mono (le_whole (moving T))).trans_eq
    (standard_power_domain origin _)
  omega

private def defect (a : (power l).X) (Z : Subvariety B.X) :=
  (system a k).data.e (hf.imageClosure Z)

private def truncated (a : (power l).X) (Z : Subvariety B.X) :=
  min (baseRank a + 1) (defect hf a Z)

/-- Strict drops of the truncated defect come from images with dense orbit points. -/
private theorem pullback_drops (a : (power l).X) : NonDenseDrops (truncated hf a) := by
  intro Y
  have hl (Z) : baseRank a ≤ defect hf a Z := floor_le a _
  by_cases he : defect hf a Y = baseRank a
  · refine ⟨∅,isClosed_empty,empty_ssubset.mpr Y.isIrreducible.nonempty,fun Z _ hz => ?_⟩
    have ht := hl Z
    unfold truncated at hz
    omega
  let T := hf.imageClosure Y
  let D := closure ((T : Set (power k).X) ∩ points a k)
  have hn : ¬ (Y : Set B.X) ⊆ f ⁻¹' D := by
    intro hu
    have hd : DensePoints a T := subset_antisymm (closure_minimal inter_subset_left T.isClosed)
      (closure_minimal (image_subset_iff.mpr hu) isClosed_closure)
    exact he ((special_iff_floor a T).mp ((modular_mordell_lang a T).mp hd))
  refine ⟨(Y : Set B.X) ∩ f ⁻¹' D,Y.isClosed.inter (isClosed_closure.preimage hf.continuous),
    lt_of_le_of_ne inter_subset_left (fun e => hn (e.ge.trans inter_subset_right)),fun Z hz hd => ?_⟩
  have h₀ : defect hf a Z = baseRank a := by
    have ht := hl Z
    unfold truncated at hd
    omega
  have hZ := ((special_iff_floor a (hf.imageClosure Z)).mpr h₀).dense
  have ht : (hf.imageClosure Z : Set (power k).X) ⊆ D :=
    hZ.ge.trans (closure_mono (inter_subset_inter_left _ (closure_mono (image_mono hz))))
  exact fun x hx => ⟨hz hx,ht (subset_closure ⟨x,hx,rfl⟩)⟩

private theorem image_optimal {Z : Subvariety B.X} (ho : Z ∈ optima (ℒ).data.δ (inside A)) :
    Z ∈ optima (defect hf a) (inside A) := by
  refine ⟨ho.1,fun W hw hz => ?_⟩
  have hh := difference_mono a (show hf.imageClosure Z ≤ hf.imageClosure W from closure_mono (image_mono hz.le))
  have hs := ho.2 W hw hz
  rw [pullback_defect,pullback_defect] at hs
  dsimp only at hh
  unfold defect
  omega

theorem finite_period_special (a : (power l).X) (hA : IsClosed A) :
    {Z ∈ optima (ℒ).data.δ (inside A) | Special a (hf.imageClosure Z)}.Finite := by
  letI := B.M.noetherian
  refine ((pullback_drops hf a).finite_optima _ hA).subset fun Z hz => ⟨hz.1.1,fun W hw hs => ?_⟩
  have ht := (image_optimal hf (a := a) hz.1).2 W hw hs
  have he : defect hf a Z = baseRank a := (special_iff_floor a _).mp hz.2
  unfold truncated
  omega

theorem period_optima_pullback (hd : movingDefect (hf.imageClosure Y) ≤ 1) :
    (optima (ℒ).data.δ (inside (Y : Set B.X))).Finite := by
  obtain ⟨n,b,hb⟩ := exists_constants (hf.imageClosure Y)
  have he : defect hf b Y ≤ baseRank b + 1 := hb.le.trans (add_le_add_right hd _)
  refine ((finite_period_special hf b Y.isClosed).insert Y).subset fun Z hz => ?_
  by_cases hy : Z = Y
  · exact .inl hy
  have ht := (image_optimal hf (a := b) hz).2 Y Subset.rfl (lt_of_le_of_ne (show Z ≤ Y from hz.1) hy)
  have hl : baseRank b ≤ defect hf b Z := floor_le b _
  have h₀ : defect hf b Z = baseRank b := by omega
  exact .inr ⟨hz,(special_iff_floor b _).mpr h₀⟩

theorem numerical_pullback (hd : movingDefect (hf.imageClosure (whole B.X)) ≤ 1) :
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

theorem bku_pullback (hd : movingDefect (hf.imageClosure (whole B.X)) ≤ 1)
    (hs : ∀ Y ∈ maximalMembers (inside ((ℒ).chosenPeriodMap hg ⁻¹' (ℒ).hodgeSingular hg)),
      (ℒ).data.p Y = 0) :
    FiniteLocus (BKU.atypical ℒ hg) ∧ ZilberPink.locus (BKU.atypical ℒ hg) ≠ univ := by
  have ha := (ℒ).domainGeometry B.smooth hg hl
  have hc := ((ℒ).conclusion_iff_numerical_of_flat_components B.smooth ha.2.1 hs).mpr
    (numerical_pullback hf hd)
  rw [BKU.atypical_eq ℒ hg B.smooth hl hp,(ℒ).atypicalBySheaf_eq,(ℒ).atypicalByDimension_eq B.smooth hg hl]
  exact (((ℒ).chosenConclusion_iff hg B.smooth).mpr
    ⟨((ℒ).imageLocusConclusion_iff_smooth B.smooth z _).mpr hc,ha.2.2⟩).2

theorem bku_finite_singular (hd : movingDefect (hf.imageClosure (whole B.X)) ≤ 1)
    (hs : ((ℒ).hodgeSingular hg).Finite) :
    FiniteLocus (BKU.atypical ℒ hg) ∧ ZilberPink.locus (BKU.atypical ℒ hg) ≠ univ :=
  bku_pullback hf hg hl hp hd (fun _ hY => BKU.period_zero_of_finite_singular (B := B) hg hl hs hY.1)

end
end ZilberPink.Legendre.HeckeExcess.Orbit
