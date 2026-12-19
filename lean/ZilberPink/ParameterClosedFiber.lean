import ZilberPink.ParameterRootSpace

/-!
# Closedness of a local homeomorphism with constant finite fiber size
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open Topology
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {π : X → Y}

private theorem eventually_injective {I : Type} [Finite I] {y : Y} (g : I → Y → X)
    (hc : ∀ i, ContinuousAt (g i) y) (hi : Injective (fun i => g i y)) :
    ∀ᶠ w in 𝓝 y, Injective (fun i => g i w) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ _ => h
  have hd := ((hc i).prodMk (hc j)).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (hi.ne h))
  exact hd.mono fun _ he k => (he k).elim

theorem closed_constant_fibers (h : IsLocalHomeomorph π) {n : ℕ}
    (hf : ∀ y, (π ⁻¹' {y}).Finite ∧ (π ⁻¹' {y}).ncard = n) : IsClosedMap π := by
  intro A hA
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  let I := π ⁻¹' {y}
  letI := (hf y).1.to_subtype
  have ht (i : I) : ∃ g : Y → X, ContinuousAt g y ∧ g y = i.val ∧ ∀ᶠ w in 𝓝 y, π (g w) = w := by
    obtain ⟨e,he,he'⟩ := h i.val
    have hm : e i.val = y := he' ▸ i.property
    have hb : y ∈ e.target := hm ▸ e.map_source he
    refine ⟨e.symm,e.symm.continuousAt hb,?_,?_⟩
    · rw [← hm,e.left_inv he]
    filter_upwards [e.open_target.eventually_mem hb] with w hw
    rw [he',e.right_inv hw]
  choose g hc he ht using ht
  have hi : Injective (fun i => g i y) := by simpa only [he] using (Subtype.val_injective : Injective (Subtype.val : I → X))
  have hb (i : I) : ∀ᶠ w in 𝓝 y, g i w ∉ A := by
    have hh : g i y ∈ Aᶜ := by
      rw [he]
      exact fun hi => hy ⟨i.val,hi,i.property⟩
    exact (hc i).eventually (hA.isOpen_compl.eventually_mem hh)
  filter_upwards [eventually_injective g hc hi,eventually_all.mpr ht,eventually_all.mpr hb] with w hw ht' hb'
  let f := fun i => g i w
  have hk : range f = π ⁻¹' {w} := by
    refine eq_of_subset_of_ncard_le ?_ ?_ (hf w).1
    · rintro _ ⟨i,rfl⟩
      exact ht' i
    rw [← image_univ,ncard_image_of_injective _ hw,ncard_univ,Nat.card_coe_set_eq,(hf y).2,(hf w).2]
  rintro ⟨a,ha,he'⟩
  obtain ⟨i,rfl⟩ := hk.ge he'
  exact hb' i ha

end Equation
end
end ZilberPink.Energy.Characters
