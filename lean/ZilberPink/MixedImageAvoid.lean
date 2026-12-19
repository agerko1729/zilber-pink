import ZilberPink.MixedImageProject

/-!
# A full branch cannot be covered by images of smaller dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch
variable (P : ImagePatch n)

theorem avoids (B : Set (ImagePatch n)) (hB : B.Countable) (hb : ∀ Q ∈ B, Q.rank < P.rank)
    {t : Vec P.F.d} (ht : t ∈ P.F.U) :
    ∃ᶠ u in 𝓝 t, P.F.f u ∉ ⋃ Q ∈ B, Q.region := by
  by_contra! h
  obtain ⟨u,hu,hU,hh⟩ := ((P.full t ht).and_eventually
    ((P.F.isOpen.eventually_mem ht).and h.eventually_nhds)).exists
  obtain ⟨π,hπ⟩ := P.projection hU hu
  let T := ⋃ Q ∈ B, π '' Q.region
  have hT : IsMeagre T := isMeagre_biUnion hB fun Q hq => Q.meagre_project (hb Q hq) π
  have he : T ∈ 𝓝 (π (P.F.f u)) := by
    rw [← hπ,mem_map]
    filter_upwards [hh] with v hv
    obtain ⟨Q,hq,hv⟩ := mem_iUnion₂.mp hv
    exact mem_iUnion₂.mpr ⟨Q,hq,_,hv,rfl⟩
  obtain ⟨U,hs,ho,hy⟩ := mem_nhds_iff.mp he
  exact not_isMeagre_of_isOpen ho ⟨_,hy⟩ (hT.mono hs)

end ImagePatch
end
end ZilberPink.Coordinates
