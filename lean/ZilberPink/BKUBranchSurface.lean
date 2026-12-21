import ZilberPink.BKUBranchDivisors
import ZilberPink.SmoothIntrinsicHeight

/-!
# On a surface it suffices to count curves and bound the heights of the remaining points
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

variable (B : ModelObj) {r : ℕ} (V : Variation B.M r) {S : Set (Subvariety B.X)}
    (hd : sdim (whole B.X) = 2) (hn : whole B.X ∉ S)

def curvesIn {X : Type} [TopologicalSpace X] (S : Set (Subvariety X)) :=
  {Y ∈ S | sdim Y = 1}

/-- These points are maximal for inclusion in the given family.
No assumption of isolation in the classical topology is made. -/
def outsideCurves {X : Type} [TopologicalSpace X] [T1Space X] (S : Set (Subvariety X)) :=
  {x | point x ∈ S ∧ ∀ Y ∈ curvesIn S, x ∉ (Y : Set X)}

include hd hn in
theorem surface_maximal :
    maximalMembers S = curvesIn S ∪ (point '' outsideCurves S) := by
  have ht (Y : Subvariety B.X) (hY : Y ∈ S) : sdim Y < 2 := by
    rw [←hd]
    exact sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) (fun he => hn (he ▸ hY)))
  ext Y
  constructor
  · rintro ⟨hy,hm⟩
    by_cases he : sdim Y = 1
    · exact Or.inl ⟨hy,he⟩
    obtain ⟨x,hx⟩ := Y.isIrreducible.1
    have hl : point x ≤ Y := singleton_subset_iff.mpr hx
    have heq : point x = Y := hl.eq_or_lt.resolve_right (by
      intro h
      have ha := sdim_strictMono B.smooth.1 h
      have hb := ht Y hy
      rw [B.point_dim] at ha
      omega)
    refine Or.inr ⟨x,⟨heq.symm ▸ hy,?_⟩,heq⟩
    rintro Z ⟨hz,hdz⟩ hxz
    have hl' : point x ≤ Z := singleton_subset_iff.mpr hxz
    exact hm Z hz (lt_of_le_of_ne (heq ▸ hl') (fun h => he (h.symm ▸ hdz)))
  rintro (⟨hy,he⟩ | ⟨x,⟨hx,hx'⟩,rfl⟩)
  · refine ⟨hy,fun Z hz hl => ?_⟩
    have ha := sdim_strictMono B.smooth.1 hl
    have hb := ht Z hz
    omega
  refine ⟨hx,fun Z hz hl => ?_⟩
  have ha := sdim_strictMono B.smooth.1 hl
  have hb := ht Z hz
  rw [B.point_dim] at ha
  exact hx' Z ⟨hz,by omega⟩ (hl.le (mem_singleton _))

include hd hn in
theorem surface_criterion (hs : S ⊆ V.data.special) :
    (maximalMembers S).Finite ↔ (curvesIn S).Finite ∧
      ∃ H : ℕ, ∀ x ∈ outsideCurves S, V.intrinsicHeight (point x) ≤ H := by
  rw [surface_maximal B hd hn,finite_union]
  refine and_congr_right fun _ => ⟨fun hf => ?_,?_⟩
  · obtain ⟨H,hH⟩ := (hf.image V.intrinsicHeight).bddAbove
    exact ⟨H,fun x hx => hH ⟨point x,⟨x,hx,rfl⟩,rfl⟩⟩
  rintro ⟨H,hH⟩
  refine (V.finite_special_height B.smooth H).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hs hx.1,hH x hx⟩

end
end ZilberPink.Coordinates.BKU
