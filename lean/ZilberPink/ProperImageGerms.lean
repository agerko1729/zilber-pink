import ZilberPink.SheetEquations
import ZilberPink.SheetExtension
import ZilberPink.RegularSheetDimension

/-!
# Equations for compactly covered holomorphic images

All source charts have the same dense rank. Choose finitely
many good projections so that every tangent plane of this
rank is transverse to at least one kernel. Testing for a
simple sheet in any of these projections detects regularity.
-/

namespace ZilberPink.Coordinates.CompactImagePresentation

open Filter Set ComplexGerms Module
open scoped Topology

variable {n k : ℕ} {S : Set (Vec n)} {x : Vec n} (P : CompactImagePresentation S x k)

include P

theorem rank_le (hx : x ∈ S) : k ≤ n := by
  obtain ⟨i, t, ht, _⟩ := P.covers.self_of_nhds hx
  obtain ⟨u, hu⟩ := (P.full i t (P.subset i ht)).exists
  simpa [hu] using (fderiv ℂ (P.F i).f u).toLinearMap.range.finrank_le

theorem has_sheets (hx : x ∈ S) : ∃ π : Vec n →L[ℂ] Vec k, Nonempty (ExtendedSheets S x π) := by
  obtain ⟨π, hg, _⟩ := P.exists_good_projection (P.rank_le hx) ∅ countable_empty (by simp)
  exact ⟨π, hg.exists_extended_sheets⟩

theorem zerosAt (hx : x ∈ S) : ZerosAt S x := by
  obtain ⟨π, ⟨L⟩⟩ := P.has_sheets hx
  exact L.zerosAt

theorem singular_zerosAt (hx : x ∈ S) : ZerosAt {y ∈ S | ¬ RegularAt S y k} x := by
  obtain ⟨F, hg, hf⟩ := P.exists_projection_tests (P.rank_le hx)
  let L (t : ↥F) := (hg t.val t.property).exists_extended_sheets.some
  apply ((P.zerosAt hx).inter (ZerosAt.iInter (fun t => (L t).multipleAt))).congr
  filter_upwards [eventually_all.mpr (fun t => (L t).eventually_chart)] with y hy
  simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
  constructor
  · rintro ⟨h, ht⟩
    refine ⟨h, fun hr => ?_⟩
    obtain ⟨T, hi, he⟩ := hr.exists_tangent
    obtain ⟨π, hπ, hj⟩ := hf T hi
    let t : ↥F := ⟨π, hπ⟩
    exact (ht t).2 ((L t).unique_of_injOn ⟨h, (hy t).1⟩ (hy t).2 (he π hj))
  · rintro ⟨h, hn⟩
    exact ⟨h, fun t => ⟨h, fun hi => hn ((L t).regularAt_of_unique ⟨h, (hy t).1⟩ (hy t).2 hi)⟩⟩

theorem singular_any_zerosAt (hx : x ∈ S) : ZerosAt {y ∈ S | ¬ ∃ d, RegularAt S y d} x := by
  obtain ⟨π, ⟨L⟩⟩ := P.has_sheets hx
  apply (P.singular_zerosAt hx).congr
  filter_upwards [L.eventually_chart] with y hy
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    rintro ⟨d, hd⟩
    exact hn ((L.dim_eq_of_regularAt ⟨h, hy.1⟩ hy.2 hd) ▸ hd)
  · exact fun h => ⟨h.1, fun hr => h.2 ⟨k, hr⟩⟩

end ZilberPink.Coordinates.CompactImagePresentation
