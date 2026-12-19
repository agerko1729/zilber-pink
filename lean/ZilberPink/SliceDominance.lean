import ZilberPink.SliceDominanceDimension
import ZilberPink.SliceDominanceDense

/-!
# Closed relations on line slices extend from a dense set of parameters
-/

namespace ZilberPink.Coordinates.SliceDominance

open ProjectiveModel Function Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {f : X → AffineLine.Space ∅} {g : T → AffineLine.Space ∅}

variable [IrreducibleSpace X] [IrreducibleSpace T]
    (hf : M.RegularInCharts (AffineLine.model ∅) f) (hg : N.RegularInCharts (AffineLine.model ∅) g)
    (Y : Subvariety X) (Z : Subvariety T)

include hf hg

theorem propagate_right (hn : ¬ (f '' (Y : Set X)).Subsingleton)
    {H : Set T} (hs : H ⊆ (Z : Set T)) (ht : (Z : Set T) ⊆ closure H)
    {D : Set (M.Product N)} (hd : IsClosed D)
    (he : ∀ x ∈ (Y : Set X), ∀ z ∈ H, f x = g z → Product.mk x z ∈ D) :
    ∀ x ∈ (Y : Set X), ∀ z ∈ (Z : Set T), f x = g z → Product.mk x z ∈ D := by
  letI := (M.segre N).t1
  letI := (M.segre N).noetherian
  intro x hx z hz heq
  let u : M.Product N := ⟨x,z⟩
  obtain ⟨W,hW,hu⟩ := exists_maximal_inside (closed hf hg Y Z)
    (Z := ZilberPink.point u) (singleton_subset_iff.mpr ⟨hx,hz,heq⟩)
  have hp := (dominates_right hf hg Y Z hn hW).1
  have hw : (W : Set (M.Product N)) ⊆ D := by
    apply (M.regular_snd N).subset_closed_of_dense_image W (hp.symm ▸ hs) (hp.symm ▸ ht) hd
    rintro t ⟨h₁,h₂⟩
    obtain ⟨h₃,_,h₄⟩ := hW.1 h₁
    exact he _ h₃ _ h₂ h₄
  exact hw (hu (mem_singleton u))

theorem propagate_left (hn : ¬ (g '' (Z : Set T)).Subsingleton)
    {H : Set X} (hs : H ⊆ (Y : Set X)) (ht : (Y : Set X) ⊆ closure H)
    {D : Set (M.Product N)} (hd : IsClosed D)
    (he : ∀ x ∈ H, ∀ z ∈ (Z : Set T), f x = g z → Product.mk x z ∈ D) :
    ∀ x ∈ (Y : Set X), ∀ z ∈ (Z : Set T), f x = g z → Product.mk x z ∈ D := by
  letI := (M.segre N).t1
  letI := (M.segre N).noetherian
  intro x hx z hz heq
  let u : M.Product N := ⟨x,z⟩
  obtain ⟨W,hW,hu⟩ := exists_maximal_inside (closed hf hg Y Z)
    (Z := ZilberPink.point u) (singleton_subset_iff.mpr ⟨hx,hz,heq⟩)
  have hp := (dominates_left hf hg Y Z hn hW).1
  have hw : (W : Set (M.Product N)) ⊆ D := by
    apply (M.regular_fst N).subset_closed_of_dense_image W (hp.symm ▸ hs) (hp.symm ▸ ht) hd
    rintro t ⟨h₁,h₂⟩
    obtain ⟨_,h₃,h₄⟩ := hW.1 h₁
    exact he _ h₂ _ h₃ h₄
  exact hw (hu (mem_singleton u))

end
end ZilberPink.Coordinates.SliceDominance
