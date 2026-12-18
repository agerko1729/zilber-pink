import ZilberPink.DominatingSheet
import ZilberPink.GroupGerm
import ZilberPink.IntegralChange

/-!
# Changing the marking in a point-group germ

The transition matrix at the center works on a whole classical
neighborhood by local constancy.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y : Subvariety X} {G : Set (Mat r)} {i j x : X}

theorem GroupGerm.preimage (h : V.GroupGerm Y i G x) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    V.GroupGerm Y j ((V.transition hi hj).act ⁻¹' G) x := by
  have hl := (V.openPatch j x hj).and (V.locallyConstant i j x hi hj)
  apply (ProjectiveModel.Near.and h hl).mono
  rintro y ⟨hy, hyj, he⟩ hyY
  obtain ⟨hyi, hm⟩ := hy hyY
  have eq : V.transition hyi hyj = V.transition hi hj :=
    RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) he)
  refine ⟨hyj, fun A hA => ?_⟩
  rw [mem_preimage, ← eq]
  exact hm ((V.transition hyi hyj).maps_group (V.compatibility i j y hyi hyj) hA)

theorem groupGerm_preimage_iff (V : Variation M r) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    V.GroupGerm Y j ((V.transition hi hj).act ⁻¹' G) x ↔ V.GroupGerm Y i G x := by
  refine ⟨fun h => ?_, fun h => h.preimage hi hj⟩
  apply (h.preimage hj hi).mono
  intro A hA
  change (V.transition hi hj).act ((V.transition hi hj).reverse.act A) ∈ G at hA
  rwa [RationalChange.act_reverse] at hA

end ZilberPink.Coordinates.Variation
