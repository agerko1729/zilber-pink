import ZilberPink.MXSlots
import ZilberPink.ENPeriod
import ZilberPink.CFTransfer
import ZilberPink.SmoothOrbit

/-!
# Special subvarieties after taking endomorphisms

The numerical class and the optimality defect are unchanged.
There is no comparison here of the singularities of images
in two different arithmetic quotients.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem special_eq_of_orbit_shift (hs : M.Smooth) {W : Variation M s} {c : ℤ}
    (h : ∀ Z, V.data.a Z = W.data.a Z + c) : V.data.special = W.data.special := by
  ext Z
  change (∀ Y, Z < Y → V.data.g Y ≠ V.data.g Z) ↔ (∀ Y, Z < Y → W.data.g Y ≠ W.data.g Z)
  have he (Y) (hlt : Z < Y) : V.data.g Y = V.data.g Z ↔ W.data.g Y = W.data.g Z := by
    rw [eq_comm (a := V.data.g Y), eq_comm (a := W.data.g Y),
      ← V.domain_eq_iff_group_eq_smooth hs hlt.le, ← W.domain_eq_iff_group_eq_smooth hs hlt.le,
      h Z, h Y, add_left_inj]
  exact ⟨fun hZ Y hY e => hZ Y hY ((he Y hY).mpr e), fun hZ Y hY e => hZ Y hY ((he Y hY).mp e)⟩

theorem endomorphisms_special (hs : M.Smooth) : V.endomorphisms.data.special = V.data.special :=
  V.endomorphisms.special_eq_of_orbit_shift hs (c := 0) fun Z => by rw [V.endomorphisms_orbit, add_zero]

theorem endomorphisms_numerical (hs : M.Smooth) : V.endomorphisms.data.numerical = V.data.numerical := by
  have he (Z : Subvariety X) : V.endomorphisms.data.δ Z = V.data.δ Z :=
    congrArg₂ (· - ·) (V.endomorphisms_orbit Z) (V.endomorphisms_period Z)
  ext Z
  change (Z ∈ _ ∧ V.endomorphisms.data.δ Z < V.endomorphisms.data.δ (whole X)) ↔
    (Z ∈ _ ∧ V.data.δ Z < V.data.δ (whole X))
  rw [he, he, V.endomorphisms_special hs]

theorem endomorphisms_defect : V.endomorphisms.data.e = V.data.e :=
  funext fun Z => congrArg (· - sdim Z) (V.endomorphisms_orbit Z)

theorem endomorphisms_finiteOptima : V.endomorphisms.FiniteOptima ↔ V.FiniteOptima := by
  unfold FiniteOptima
  rw [V.endomorphisms_defect]

end ZilberPink.Coordinates.Variation
