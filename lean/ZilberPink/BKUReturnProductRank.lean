import ZilberPink.BKUFiberBranchAdditive
import ZilberPink.MKAdjoint
import ZilberPink.ProductOrbitDrop

/-!
# External sums with one unrestricted factor

If monodromy accounts for the orbit dimension on the unrestricted
factor, the two generic orbit dimensions add. The other factor may
be restricted to any irreducible subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight)

theorem orbitFromMonodromy_of_filling (hp : V.data.a (whole A.X) ≤ V.data.p (whole A.X)) :
    V.OrbitFromMonodromy := by
  let z : A.X := Classical.arbitrary _
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  exact D.orbitFromMonodromy_iff.mpr
    (((V.endSubsystem_representation A.smooth z D.moving).orbit_le _).antisymm (hp.trans (D.period_le_moving _)))

theorem productSum_domain_le (Y : Subvariety (A.product B).X) :
    (V.productSum W hw).data.a Y ≤
      V.data.a ((A.M.regular_fst B.M).imageClosure Y) + W.data.a ((A.M.regular_snd B.M).imageClosure Y) := by
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  have h := (W.pullback g).directSum_domain_le (V.pullback f) hw Y
  rw [(V.pullback_ranks f A.smooth Y).2, (W.pullback_ranks g B.smooth Y).2] at h
  exact h.trans_eq (add_comm _ _)

theorem productSum_domain_left (hW : W.OrbitFromMonodromy) (Z : Subvariety A.X) :
    (V.productSum W hw).data.a (A.M.productVariety B.M Z (whole B.X)) =
      V.data.a Z + W.data.a (whole B.X) := by
  apply le_antisymm
  · have h := V.productSum_domain_le W hw (A.M.productVariety B.M Z (whole B.X))
    rwa [product_image_fst, product_image_snd] at h
  obtain ⟨x,hx,he⟩ := (V.domain_isGreatest Z).1
  let C := V.pullback (B.M.regular_const A.M x)
  have hC : (W.directSum C hw).data.a (whole B.X) = V.pointOrbitRank x + W.data.a (whole B.X) :=
    (W.directSum_rank_comm C hw.symm _).symm.trans (W.frozen_sum_rank V hw.symm hW x)
  obtain ⟨y,hy,ht⟩ := ((W.directSum C hw).domain_isGreatest (whole B.X)).1
  rw [← he, ← hC, ← ht]
  exact ((V.productSum W hw).domain_isGreatest _).2 ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩

theorem productSum_domain_right (hV : V.OrbitFromMonodromy) (Z : Subvariety B.X) :
    (V.productSum W hw).data.a (A.M.productVariety B.M (whole A.X) Z) =
      V.data.a (whole A.X) + W.data.a Z := by
  apply le_antisymm
  · have h := V.productSum_domain_le W hw (A.M.productVariety B.M (whole A.X) Z)
    rwa [product_image_fst, product_image_snd] at h
  obtain ⟨y,hy,he⟩ := (W.domain_isGreatest Z).1
  let C := W.pullback (A.M.regular_const B.M y)
  have hC : (C.directSum V hw).data.a (whole A.X) = W.pointOrbitRank y + V.data.a (whole A.X) :=
    V.frozen_sum_rank W hw hV y
  obtain ⟨x,hx,ht⟩ := ((C.directSum V hw).domain_isGreatest (whole A.X)).1
  rw [add_comm, ← he, ← hC, ← ht]
  exact ((V.productSum W hw).domain_isGreatest _).2 ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩

end
end ZilberPink.Coordinates.Variation
