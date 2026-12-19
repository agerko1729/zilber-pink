import ZilberPink.AdherencePropagation

/-!
# From a countable family of leaf images to the closed cover for a restart
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {d : ℕ} {S U : Set (Vec d)} {I : Type} [Countable I] {X : I → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, SigmaCompactSpace (X i)]

/-- No rank bound is necessary on the original presentations. -/
theorem RestartCover.of_images (F : ∀ i, C(X i,Vec d))
    (hc : ∀ y ∈ S ∩ U, ∃ i, y ∈ range (F i))
    (hr : ∀ i y, y ∈ S ∩ U → (∃ k, RegularAt S y k) →
      (∀ j, IsAlgebraic ℚ (y j)) → (∀ᶠ z in 𝓝 y, z ∈ S → z ∈ range (F i)) →
      Nonempty (ArithmeticLeaf S y)) : Nonempty (RestartCover S U) := by
  let C := fun (a : I × ℕ) => F a.1 '' compactCovering (X a.1) a.2
  refine ⟨I × ℕ,inferInstance,C,fun a =>
    ((isCompact_compactCovering _ _).image (F a.1).continuous).isClosed,?_,?_⟩
  · intro y hy
    obtain ⟨i,t,ht⟩ := hc y hy
    have h : t ∈ ⋃ n, compactCovering (X i) n := by rw [iUnion_compactCovering]; trivial
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨(i,n),t,hn,ht⟩
  intro a y hy he ha h
  exact hr a.1 y hy he ha (h.mono fun z hz hs => image_subset_range _ _ (hz hs))
end
end ZilberPink.ComplexGerms
