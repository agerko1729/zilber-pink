import ZilberPink.TrialSmoothBlend

/-!
# A smooth metric on the chosen compact region with the original exterior values
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

omit [Group F] in
private theorem nearby (T : Sheet X) (p : Ω) (hp : X.z p ∈ T.region) (he : T.lift (X.z p) = p) :
    ∀ᶠ q in 𝓝 p, T.lift (X.z q) = q := by
  have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  have hc := (T.cont _ hp).continuousAt (T.open_region.mem_nhds hp)
  have ht : Tendsto (T.lift ∘ X.z) (𝓝 p) (𝓝 p) := by
    simpa only [Function.comp_apply,he] using (hc.comp hz.continuousAt).tendsto
  obtain ⟨V,hv,hi⟩ := isLocallyInjective_iff_nhds.mp X.cover.isLocalHomeomorph.isLocallyInjective p
  filter_upwards [hv,ht.eventually hv,hz.continuousAt.eventually (T.open_region.mem_nhds hp)] with q hq hh hy
  exact hi hh hq (Subtype.ext (T.proj _ hy))

def metric {n : ℕ} (h : Ready H B n) : FlatMetric X ρ where
  value := field H B n
  pos p := blend_pos (mean_pos H n p) (H.pos p) (B.range _)
  localForm p := field H B n ∘ (exists_sheet_at (X := X) p).choose.lift
  smooth p := (flatSmooth_iff _ _).mpr (smooth_field H B h _ (exists_sheet_at (X := X) p).choose_spec.1)
  agrees p := by
    obtain ⟨ht,he⟩ := (exists_sheet_at (X := X) p).choose_spec
    exact (nearby _ p ht he).mono fun _ h => congrArg _ h.symm

  equivariant a p := by
    have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
    simp only [field,he,mean_equivariant,H.equivariant,blend_change]

def approx (n : ℕ) : FlatMetric X ρ := by
  classical
  exact if h : Ready H B n then metric H B h else H

theorem approx_value {n : ℕ} (h : Ready H B n) : (approx H B n).value = field H B n := by
  rw [approx,dif_pos h]; rfl

theorem approx_off (n : ℕ) (p : Ω) (hp : X.z p ∉ tsupport B.f) : (approx H B n).value p = H.value p := by
  by_cases h : Ready H B n
  · simp [approx_value H B h,field,blend,image_eq_zero_of_notMem_tsupport hp]
  rw [approx,dif_neg h]

theorem approx_smooth {n : ℕ} (h : Ready H B n) {p : Ω} (hp : X.z p ∈ D) :
    Smooth ((approx H B n).localForm p) (X.z p) := by
  rw [approx,dif_pos h]
  let L := (exists_sheet_at (X := X) p).choose
  have hL : X.z p ∈ L.region := (exists_sheet_at (X := X) p).choose_spec.1
  have hh : X.z p ∈ tsupport B.f := subset_closure (show B.f (X.z p) ≠ 0 by rw [(B.one _ hp).self_of_nhds]; simp)
  apply (h _ hh L hL).congr
  filter_upwards [germ H B n L hL,B.one _ hp] with y hy he
  change (field H B n ∘ L.lift) y = _
  simp only [hy,blendField,blend,he,one_smul,sub_self,zero_smul,add_zero]

end
end ZilberPink.Energy.TrialSmooth
