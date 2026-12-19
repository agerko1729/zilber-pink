import ZilberPink.PointDropHeight
import ZilberPink.EmbeddedPeriodCriterion

/-!
# Maximal point exceptions on a period embedding
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- Singletons maximal among all irreducible subvarieties with a
strict source-defect drop. This is an order condition. -/
def maximalPointDrops : Set A.X :=
  {x | V.data.e (point x) < V.data.e (whole A.X) ∧
    ∀ Y : Subvariety A.X, x ∈ (Y : Set A.X) → V.data.e Y < V.data.e (whole A.X) → Y = point x}

theorem exists_special_defect_le (Y : Subvariety A.X) :
    ∃ Z ∈ V.data.special, Y ≤ Z ∧ V.data.e Z ≤ V.data.e Y := by
  obtain ⟨Z,hz,hy,hg⟩ := V.exists_special_above A.smooth.1 Y
  refine ⟨Z,hz,hy,?_⟩
  have ha := V.domain_eq_smooth A.smooth hy hg.symm
  have hd := (sdim_strictMono A.smooth.1).monotone hy
  simp only [source_defect_sdim]
  omega

theorem maximalPointDrops_special {x : A.X} (h : x ∈ V.maximalPointDrops) : point x ∈ V.data.special := by
  obtain ⟨Z,hz,hy,he⟩ := V.exists_special_defect_le (point x)
  rwa [h.2 Z (hy rfl) (he.trans_lt h.1)] at hz

theorem maximalPointDrops_iff (he : ∀ Y, V.data.p Y = sdim Y) (x : A.X) :
    x ∈ V.maximalPointDrops ↔ point x ∈ maximalMembers V.data.numerical := by
  have he' (Y : Subvariety A.X) : V.data.δ Y = V.data.e Y := congrArg (V.data.a Y - ·) (he Y)
  have hn (Y : Subvariety A.X) :
      Y ∈ V.data.numerical ↔ Y ∈ V.data.special ∧ V.data.e Y < V.data.e (whole A.X) := by
    change (_ ∧ V.data.δ Y < V.data.δ (whole A.X)) ↔ _
    rw [he',he']
  constructor
  · intro h
    exact ⟨(hn _).mpr ⟨V.maximalPointDrops_special h,h.1⟩,fun Y hy hlt =>
      hlt.ne' (h.2 Y (hlt.le rfl) ((hn _).mp hy).2)⟩
  rintro ⟨hx,hm⟩
  refine ⟨((hn _).mp hx).2,fun Y hy hd => ?_⟩
  have hle : point x ≤ Y := singleton_subset_iff.mpr hy
  obtain ⟨Z,hz,hyz,heZ⟩ := V.exists_special_defect_le Y
  by_contra hg
  exact hm Z ((hn _).mpr ⟨hz,heZ.trans_lt hd⟩) ((lt_of_le_of_ne hle (Ne.symm hg)).trans_le hyz)

end Variation
end
end ZilberPink.Coordinates
