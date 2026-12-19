import ZilberPink.ABXInverse
import ZilberPink.ABYDimension
import ZilberPink.ABZInduction
import ZilberPink.TRRealization

/-!
# Finiteness of source optima under arbitrary regular pullback

A smaller exceptional input absorbs all failures of the
relative dimension inequality. No properness or bound
on the fibers of the regular map is needed.
-/

namespace ZilberPink.Coordinates

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

namespace ProjectiveModel.RegularInCharts

theorem exceptional_lt (hf : M.RegularInCharts N f) (Y : Subvariety X) :
    hf.exceptional Y ⊂ (Y : Set X) := by
  obtain ⟨E,hE,hEY,he⟩ := hf.exists_large_inverse_image Y
  obtain ⟨F,hF,hFY,hf'⟩ := hf.generic_relative_dim Y
  have hle : hf.exceptional Y ⊆ E ∪ F := by
    apply closure_minimal _ (hE.union hF)
    refine iUnion_subset fun Z => iUnion_subset fun hZ => iUnion_subset fun hn => ?_
    by_contra h
    apply hn
    intro C hC hC'
    obtain ⟨W,hw,hw',hc,hd⟩ := he Z C hZ (fun h' => h (h'.trans subset_union_left)) hC hC'
    have hh := hf' Z hZ (fun h' => h (h'.trans subset_union_right))
    exact ⟨W,hw,hw',hc,by omega⟩
  refine lt_of_le_of_ne (hf.exceptional_le Y) fun h => ?_
  obtain ⟨x,hx,he,hf⟩ := Y.isIrreducible.2 Eᶜ Fᶜ hE.isOpen_compl hF.isOpen_compl
    (not_subset.mp hEY.not_ge) (not_subset.mp hFY)
  exact (hle (h.ge hx)).elim he hf

end ProjectiveModel.RegularInCharts

variable [IrreducibleSpace X] [IrreducibleSpace T] {r : ℕ} {V : Variation N r}

theorem Variation.FiniteOptima.regular_pullback (h : V.FiniteOptima)
    (hf : M.RegularInCharts N f) (hs : N.Smooth) : (V.pullback hf).FiniteOptima := by
  intro A hA
  have he := hf.pullback_induction V hs (Allowed := fun _ => True) (P := fun _ => True) (Q := fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun Y _ => ⟨hf.exceptional_lt Y,trivial⟩)
    (fun Y _ => ⟨h _ (hf.imageClosure Y).isClosed,fun _ _ => trivial⟩) (fun _ _ _ _ _ _ => trivial) hA trivial
  exact he.1

end ZilberPink.Coordinates
