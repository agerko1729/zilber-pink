import ZilberPink.ProductOrbitDrop

/-!
# Amplifying a Zariski dense failure of the generic codimension bound
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A B : ModelObj} {r s t : ℕ} (U : Variation A.M r)

/-- Every nonempty open meets an irreducible subvariety with source defect
at least k below the source defect of the whole. -/
def DenseDrop (k : ℕ) : Prop :=
  ∀ O : Set A.X, IsOpen O → O.Nonempty → ∃ Y : Subvariety A.X,
    ((Y : Set A.X) ∩ O).Nonempty ∧ (k : ℤ) ≤ U.data.e (whole A.X) - U.data.e Y

theorem denseDrop_zero : U.DenseDrop 0 := by
  rintro O _ ⟨x,hx⟩
  exact ⟨whole A.X,⟨x,mem_univ _,hx⟩,by simp⟩

theorem denseDrop_one_iff : U.DenseDrop 1 ↔ ¬ U.OpenOrbitBound := by
  unfold DenseDrop OpenOrbitBound
  push Not
  constructor
  · intro h O ho hn
    obtain ⟨Y,hy,hd⟩ := h O ho hn
    refine ⟨Y,hy,?_⟩
    simp only [source_defect_sdim] at hd
    omega
  intro h O ho hn
  obtain ⟨Y,hy,hd⟩ := h O ho hn
  refine ⟨Y,hy,?_⟩
  simp only [source_defect_sdim]
  omega

variable {U} {V : Variation B.M s} {W : Variation (A.product B).M t} {i j : ℕ}

theorem DenseDrop.product (h : U.DenseDrop i) (k : V.DenseDrop j)
    (hU : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hV : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M))) :
    DenseDrop (A := A.product B) W (i+j) := by
  rintro O ho ⟨w,hw⟩
  obtain ⟨Y,⟨x,hx,hx'⟩,hi⟩ := h _ (ho.preimage (A.M.regular_mk_right B.M w.snd).continuous) ⟨w.fst,hw⟩
  obtain ⟨Z,⟨y,hy,hy'⟩,hj⟩ := k _ (ho.preimage (A.M.regular_mk_left B.M x).continuous) ⟨w.snd,hx'⟩
  refine ⟨A.M.productVariety B.M Y Z,⟨⟨x,y⟩,⟨hx,hy⟩,hy'⟩,?_⟩
  exact (Nat.cast_add i j).le.trans ((add_le_add hi hj).trans (defect_drop_product Y Z U V W hU hV))

end Variation
end
end ZilberPink.Coordinates
