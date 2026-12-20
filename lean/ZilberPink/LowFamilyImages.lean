import ZilberPink.Base
import Mathlib.Analysis.Analytic.Composition

/-!
# Countable unions of lower-dimensional analytic images
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace LowerDimension

variable {d k n q : ℕ}

/-- The maps only have to be analytic in neighborhoods of
the points used. The source subsets can be arbitrary. -/
inductive Small (d : ℕ) : Set (Vec q) → Prop
  | image {k : ℕ} {U : Set (Vec k)} {f : Vec k → Vec q} :
      k < d → AnalyticOnNhd ℂ f U → Small d (f '' U)
  | subset {A B : Set (Vec q)} : Small d B → A ⊆ B → Small d A
  | union {ι : Type} [Countable ι] {A : ι → Set (Vec q)} :
      (∀ i, Small d (A i)) → Small d (⋃ i, A i)

theorem Small.map {S : Set (Vec n)} (h : Small d S) {f : Vec n → Vec q} {T : Set (Vec n)}
    (hf : AnalyticOnNhd ℂ f T) : Small d (f '' (S ∩ T)) := by
  induction h with
  | @image k U g hk hg =>
    have ha : AnalyticOnNhd ℂ (f ∘ g) (U ∩ g ⁻¹' T) :=
      fun x hx => (hf _ hx.2).comp (hg _ hx.1)
    apply (Small.image hk ha).subset
    rintro _ ⟨_,⟨⟨x,hx,rfl⟩,ht⟩,rfl⟩
    exact ⟨x,⟨hx,ht⟩,rfl⟩
  | subset _ hs ih => exact ih.subset (image_mono (inter_subset_inter_left T hs))
  | union _ ih => rw [iUnion_inter,image_iUnion]; exact Small.union ih

theorem Small.project {S : Set (Vec n)} (h : Small d S) {f : Vec n → Vec q}
    (hf : ∀ x, AnalyticAt ℂ f x) : Small d (f '' S) := by
  simpa only [inter_univ] using h.map (T := univ) (fun x _ => hf x)

theorem Small.of_near {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {S : Set X} {g : X → Vec q} (h : ∀ x ∈ S, ∃ T : Set (Vec q), Small d T ∧ ∀ᶠ y in 𝓝 x, y ∈ S → g y ∈ T) :
    Small d (g '' S) := by
  choose T ht hu using h
  let U := fun x hx => {y | y ∈ S → g y ∈ T x hx}
  obtain ⟨B,hB,he⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  haveI : Countable B := hB.to_subtype
  apply (Small.union (fun x : B => ht x.val.val x.val.property)).subset
  rintro z ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (he hy)
  exact mem_iUnion_of_mem (⟨x,hx⟩ : B) (hv hy)

end LowerDimension
end
end ZilberPink.Coordinates
