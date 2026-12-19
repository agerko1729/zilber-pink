import ZilberPink.ZEEnds
import ZilberPink.YPPlane

/-!
# The peripheral path of a plane domain

The two simply connected sectors give path connectivity.
A positively oriented circle defines a peripheral label
on the path cover based at its initial point.
-/

namespace ZilberPink.Energy.Hermitian.EndAngle

open Set PathCover

variable {p : ℂ} {U : Set ℂ} {r : ℝ}

theorem Geometry.connected (h : Geometry p U) : PathConnectedSpace U := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  rw [← h.cover]
  apply (h.simple (radial_sector (.inl rfl))).isPathConnected.union
    (h.simple (radial_sector (.inr rfl))).isPathConnected
  obtain ⟨z,hz⟩ := (h.simple (radial_lobe (s := 1) (.inl rfl))).nonempty
  exact ⟨z,lobe_subset (.inl rfl) hz⟩

noncomputable def start (hm : ∀ t, around p r t ∈ U) : U := ⟨around p r 0,hm 0⟩

noncomputable def turn (hm : ∀ t, around p r t ∈ U) : Path (start hm) (start hm) where
  toFun t := ⟨around p r t.val,hm t.val⟩
  continuous_toFun := ((continuous_around p r).comp continuous_subtype_val).subtype_mk _
  source' := rfl
  target' := Subtype.ext (around_one p r)

theorem peripheral_turn (ho : IsOpen U) (hc : PathConnectedSpace U) (hm : ∀ t, around p r t ∈ U) :
    PeripheralLoop (plane ho hc (start hm)) p r (.fromPath (.mk (turn hm))) :=
  ⟨point _,(lift (point _) (turn hm)).cast rfl (loop_end (turn hm)).symm,fun _ => rfl⟩

end ZilberPink.Energy.Hermitian.EndAngle
