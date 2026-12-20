import Mathlib.Topology.Baire.LocallyCompactRegular
import ZilberPink.RealScaleIdentity

/-!
# Avoiding countably many complex zero sets simultaneously on the real slice
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Metric
variable {k : ℕ}

variable {U : Set (Vec k)}
local notation "A" => ((Subtype.val : realSlice k → Vec k) ⁻¹' U)

private theorem dense_avoid (ho : IsOpen U) (hc : IsPreconnected U)
    {f : Vec k → ℂ} (hf : AnalyticOnNhd ℂ f U) (hne : ∃ x ∈ U, f x ≠ 0) :
    IsOpen {x : A | f x.val.val ≠ 0} ∧ Dense {x : A | f x.val.val ≠ 0} := by
  have hA : IsOpen A := ho.preimage continuous_subtype_val
  have hf' : Continuous (fun x : A => f x.val.val) := continuous_iff_continuousAt.mpr fun x =>
    (hf _ x.property).continuousAt.comp_of_eq
      (show ContinuousAt (fun u : A => u.val.val) x from (continuous_subtype_val.comp continuous_subtype_val).continuousAt) rfl
  refine ⟨isOpen_ne_fun hf' continuous_const,dense_iff_inter_open.mpr ?_⟩
  intro V hV ⟨v,hv⟩
  by_contra hn
  have hV' := hA.isOpenMap_subtype_val V hV
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hV'
  have hx : v.val ∈ Subtype.val ⁻¹' W := he.symm ▸ mem_image_of_mem _ hv
  have hz : ∀ᶠ y in 𝓝 v.val.val, y ∈ realSlice k → f y = 0 := by
    filter_upwards [hW.mem_nhds hx] with y hy hr
    have hh : (⟨y,hr⟩ : realSlice k) ∈ Subtype.val '' V := he ▸ hy
    obtain ⟨w,hw,he⟩ := hh
    by_contra h
    exact hn ⟨w,hw,by change f w.val.val ≠ 0;rw [he];exact h⟩
  obtain ⟨x,hx,hf'⟩ := hne
  exact hf' (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc v.property
    (realSlice_identity v.val.property (hf _ v.property) hz) hx)

theorem real_avoid {I : Type} [Countable I] (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U)
    (f : I → Vec k → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (f i) U) (hn : ∀ i, ∃ x ∈ U, f i x ≠ 0) :
    ∃ x ∈ U, x ∈ realSlice k ∧ ∀ i, f i x ≠ 0 := by
  letI : LocallyCompactSpace (realSlice k) := (realSlice_closed k).locallyCompactSpace
  haveI : BaireSpace A := (ho.preimage continuous_subtype_val).baireSpace
  haveI : Nonempty A := ⟨⟨⟨0,fun _ => rfl⟩,h₀⟩⟩
  have h := fun i => dense_avoid ho hc (ha i) (hn i)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen (fun i => (h i).1) (fun i => (h i).2)).nonempty
  exact ⟨x.val.val,x.property,x.val.property,mem_iInter.mp hx⟩
end
end ZilberPink.Precision.RealScale
