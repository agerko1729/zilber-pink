import ZilberPink.GenericSliceTest
import ZilberPink.SliceDominance

/-!
# Density on all but countably many fibers of a map to the affine line
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GenericSlice

open ProjectiveModel
variable {A B : ModelObj}

variable {f : A.X → Line} (hf : A.M.RegularInCharts (AffineLine.model ∅) f)
    {S : Set A.X} (hs : Dense S) (hv : Swept f S)
include hf hs hv

/-- In a fixed coefficient space, infinitely many exceptional values
would give an irreducible family varying along the line. Propagate
vanishing first in this family and then along the swept locus. -/
theorem finite_witness_values (F : Families A) : (parameter f F '' witnesses f S F).Finite := by
  let B := probe F
  let g := parameter f F
  let H := witnesses f S F
  let D := {v : A.M.Product B.M | v.fst ∈ fiber F v.snd.snd}
  have hd : IsClosed D := closed_incidence F
  have hg : B.M.RegularInCharts (AffineLine.model ∅) g := hf.comp (A.M.regular_fst (Param F.1).M)
  by_contra hi
  obtain ⟨Z,hZ,hn⟩ := varying_component (A := B) g hi
  have he : ∀ x ∈ S, ∀ t ∈ (Z : Set B.X), f x = g t → Product.mk x t ∈ D := by
    intro x hx
    obtain ⟨Y,hy,hle,hf'⟩ := hv x hx
    apply SliceDominance.propagate_right hf hg Y Z hf' inter_subset_right hZ hd _ x hy
    intro u hu t ht he
    exact ht.1.2 u (hle hu) he
  have ha := SliceDominance.propagate_left hf hg (whole A.X) Z hn (subset_univ S) (fun x _ => hs x) hd he
  have hnon : (H ∩ (Z : Set B.X)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hZ
    obtain ⟨t,ht⟩ := Z.isIrreducible.nonempty
    exact hZ ht
  obtain ⟨t,ht,ht'⟩ := hnon
  exact ht.1 (ha t.fst (mem_univ _) t ht' rfl)

theorem countable_exceptions : (exceptions f S).Countable :=
  (countable_iUnion (fun F => (finite_witness_values hf hs hv F).countable)).mono (exceptions_subset f S)

end GenericSlice
end
end ZilberPink.Coordinates
