import ZilberPink.MixedImageResidual

/-!
# Analytic equations for compactly covered images of mixed dimensions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch

theorem Presents.zerosAt {B : Set (ImagePatch n)} (h : Presents B S x k) : ZerosAt (closure S) x := by
  induction k generalizing B S with
  | zero =>
    apply h.zeros_high.congr
    filter_upwards [h.covers_closure] with y hy
    refine ⟨fun he => h.high_maps he,fun he => ?_⟩
    obtain ⟨P,hp,ht⟩ := mem_iUnion₂.mp (hy he)
    exact mem_iUnion₂.mpr ⟨P,⟨hp,Nat.eq_zero_of_le_zero (h.bound P hp)⟩,P.core_subset ht⟩
  | succ k ih =>
    let T := regions (top B (k+1))
    obtain ⟨B',hB⟩ := (h.residual rfl).presents
    have he : closure S = T ∪ closure (closure S \ T) := by
      refine Subset.antisymm (fun y hy => ?_) (union_subset h.high_maps (closure_minimal (fun _ hv => hv.1) isClosed_closure))
      by_cases hh : y ∈ T
      · exact Or.inl hh
      exact Or.inr (subset_closure ⟨hy,hh⟩)
    rw [he]
    exact h.zeros_high.union (ih hB)

theorem Charted.zerosAt (h : Charted S x k) : ZerosAt (closure S) x :=
  h.presents.choose_spec.zerosAt

end ImagePatch
end
end ZilberPink.Coordinates
