import ZilberPink.AnalyticImageBoundary
import ZilberPink.SheetAssembly

/-!
# A proper projection with analytic sheets

Only the fibers outside the closed exceptional set are ordered.
The closure property governs the fibers over exceptional values.
-/

namespace ZilberPink.Coordinates

open Set

variable {n k : ℕ}

/-- Local projection data around a specified center. -/
structure ProjectedSheets (S : Set (Vec n)) (x : Vec n) (π : Vec n →L[ℂ] Vec k) where
  U : Set (Vec k)
  V : Set (Vec n)
  E : Set (Vec k)
  T : Set (Vec k)
  open_U : IsOpen U
  convex_U : Convex ℝ U
  center_U : π x ∈ U
  open_V : IsOpen V
  center_V : x ∈ V
  bounded_V : Bornology.IsBounded V
  compact : IsCompact (S ∩ closure V)
  no_boundary : ∀ y ∈ S ∩ closure V, π y ∈ U → y ∈ V
  isolates : ∀ y ∈ S ∩ V, π y = π x → y = x
  closed_E : IsClosed E
  thin : ThinImage T
  subset_thin : E ⊆ T
  open_diff : IsOpen (U \ E)
  connected_diff : IsPreconnected (U \ E)
  dense : ∀ y ∈ S ∩ V, π y ∈ U → y ∈ closure ((S ∩ V) ∩ π ⁻¹' (U \ E))
  N : ℕ
  G : Fin N → Vec k → Vec n
  assembly : ComplexGerms.SheetAssembly (fun u => {y ∈ S ∩ V | π y = u}) (U \ E) G

theorem ThinImage.isPreconnected_diff {T U E : Set (Vec k)} (h : ThinImage T)
    (he : E ⊆ T) (ho : IsOpen (U \ E)) (hc : Convex ℝ U) : IsPreconnected (U \ E) := by
  intro P Q hp hq hs hP hQ
  obtain ⟨p, hp', q, hq', hd⟩ := h.exists_segment (ho.inter hp) hP (ho.inter hq) hQ
  have ht : segment ℝ p q ⊆ U \ E := fun y hy =>
    ⟨hc.segment_subset hp'.1.1 hq'.1.1 hy, fun h => Set.disjoint_left.mp hd hy (he h)⟩
  obtain ⟨y, hy, hy'⟩ := (convex_segment p q).isPreconnected P Q hp hq (ht.trans hs)
    ⟨p, left_mem_segment _ _ _, hp'.2⟩ ⟨q, right_mem_segment _ _ _, hq'.2⟩
  exact ⟨y, ht hy, hy'⟩

end ZilberPink.Coordinates
