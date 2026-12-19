import ZilberPink.CharacterInvariant
import Mathlib.Topology.Connected.LocPathConnected

/-!
# Continuing a label along paths
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Sheets
variable {B : Type*} [TopologicalSpace B] {L : B → Type*} (D : Sheets B L)

variable [LocPathConnectedSpace B]

def narrow : Sheets B L where
  patch x := pathComponentIn (D.patch x) x
  mem x := JoinedIn.refl (D.mem x)
  opened x := (D.opened x).pathComponentIn x
  tr x y h := D.tr x y (JoinedIn.target_mem h)
  self x a := D.self x a
  agree x y h := (D.agree x y (JoinedIn.target_mem h)).mono fun _ hz j k a =>
    hz (JoinedIn.target_mem j) (JoinedIn.target_mem k) a

theorem joined_narrow (x y : B) (hy : y ∈ D.narrow.patch x) (a : L x) :
    Joined (⟨x,a⟩ : D.Total) ⟨y,D.narrow.tr x y hy a⟩ := by
  obtain ⟨γ,hγ⟩ := show JoinedIn (D.patch x) x y from hy
  let α : Path (⟨x,D.mem x⟩ : D.patch x) ⟨y,JoinedIn.target_mem hy⟩ :=
    { toFun := fun t => ⟨γ t,hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h := α.map (D.continuous_sectionAt x a)
  have he : D.sectionAt x a ⟨x,D.mem x⟩ = (⟨x,a⟩ : D.Total) := congrArg (Total.mk x) (D.self x a)
  exact ⟨h.cast he.symm rfl⟩

def reached (b : D.Total) (y : B) : Set (L y) := {a | Joined b ⟨y,a⟩}

theorem reached_invariant (b : D.Total) : D.narrow.Invariant (D.reached b) := by
  intro x y hy a
  have h := D.joined_narrow x y hy a
  exact ⟨fun he => he.trans h,fun he => he.trans h.symm⟩

end Sheets

end
end ZilberPink.Energy.Characters
