import ZilberPink.PointOrbitBound
import ZilberPink.SPLoci

/-!
# Point drops on product bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A B : ModelObj} {r s t : ℕ} (U : Variation A.M r)

theorem source_defect_point (x : A.X) : U.data.e (point x) = U.pointOrbitRank x := by
  rw [source_defect_sdim,A.point_dim,sub_zero,U.domain_point]

def DensePointDrop (k : ℕ) : Prop :=
  ∀ O : Set A.X, IsOpen O → O.Nonempty → ∃ x ∈ O, (k : ℤ) ≤ U.data.e (whole A.X) - U.pointOrbitRank x

theorem densePointDrop_zero [Subsingleton A.X] : U.DensePointDrop 0 := by
  rintro O _ ⟨x,hx⟩
  refine ⟨x,hx,?_⟩
  have he : whole A.X = point x := le_antisymm (fun y _ => Subsingleton.elim y x) (le_whole _)
  rw [he,U.source_defect_point,sub_self,Nat.cast_zero]

theorem densePointDrop_one_iff : U.DensePointDrop 1 ↔ ¬ U.OpenPointBound := by
  unfold DensePointDrop OpenPointBound
  push Not
  constructor
  · intro h O ho hn
    obtain ⟨x,hx,hd⟩ := h O ho hn
    refine ⟨x,hx,?_⟩
    rw [source_defect_sdim] at hd
    omega
  intro h O ho hn
  obtain ⟨x,hx,hd⟩ := h O ho hn
  refine ⟨x,hx,?_⟩
  rw [source_defect_sdim]
  omega

variable {U} {V : Variation B.M s} {W : Variation (A.product B).M t} {i j : ℕ}

theorem DensePointDrop.product (h : U.DensePointDrop i) (k : V.DensePointDrop j)
    (hU : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hV : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M))) :
    DensePointDrop (A := A.product B) W (i+j) := by
  rintro O ho ⟨w,hw⟩
  obtain ⟨x,hx,hi⟩ := h _ (ho.preimage (A.M.regular_mk_right B.M w.snd).continuous) ⟨w.fst,hw⟩
  obtain ⟨y,hy,hj⟩ := k _ (ho.preimage (A.M.regular_mk_left B.M x).continuous) ⟨w.snd,hx⟩
  let z : (A.product B).X := ⟨x,y⟩
  have he : A.M.productVariety B.M (point x) (point y) = point z :=
    le_antisymm (fun _ hx => ProjectiveModel.Product.ext hx.1 hx.2) (singleton_subset_iff.mpr ⟨rfl,rfl⟩)
  have ht := defect_drop_product (point x) (point y) U V W hU hV
  rw [he,U.source_defect_point,V.source_defect_point] at ht
  have hh := (add_le_add hi hj).trans ht
  change (i : ℤ) + j ≤ W.data.e (whole (A.product B).X) - W.data.e (point z) at hh
  rw [W.source_defect_point] at hh
  exact ⟨z,hy,(Nat.cast_add i j).le.trans hh⟩

end Variation
end
end ZilberPink.Coordinates
