import ZilberPink.ABGMark

/-!
# Separate row tests on replicated bands

The same marking controls every copy. The number of
copies does not occur in the estimate for the orbit
of the marking.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def bandRow (j : ℕ) (g : Γ) : A.Band j →+ ZMod (2^j) where
  toFun := A.bandTest j g
  map_zero' := (A.test j g).map_zero
  map_add' x y := by
    obtain ⟨x,rfl⟩ := (multiples A.Enlargement j).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (multiples A.Enlargement j).mkQ_surjective y
    rw [← map_add]
    exact (A.test j g).map_add x y

abbrev Wire (c j : ℕ) := Fin c → A.Band j
abbrev ScalarWire (c j : ℕ) := Fin c → ZMod (2^j)

def wireRow (c j : ℕ) (g : Γ) : A.Wire c j →+ ScalarWire c j where
  toFun x t := A.bandRow j g (x t)
  map_zero' := funext fun _ => (A.bandRow j g).map_zero
  map_add' _ _ := funext fun _ => (A.bandRow j g).map_add _ _

def wireAct (c j : ℕ) (g : Γ) : A.Wire c j →+ A.Wire c j where
  toFun x t := A.bandAct j g (x t)
  map_zero' := funext fun _ => (A.bandAct j g).map_zero
  map_add' _ _ := funext fun _ => (A.bandAct j g).map_add _ _

namespace Translates

variable {A} (S : A.Translates)

theorem wire_injective (c j : ℕ) :
    Function.Injective (fun x : A.Wire c j => fun i => A.wireRow c j (S.g i) x) := by
  intro x y h
  funext t
  apply (S.band_bijective j).1
  exact funext fun i => congrFun (congrFun h i) t

theorem wire_transport (c : ℕ) {j m : ℕ} (hj : j ≤ m) {g h : Γ} (he : S.mark m g = S.mark m h) :
    (A.wireRow c j 1).comp (A.wireAct c j g) = A.wireRow c j h :=
  AddMonoidHom.ext fun x => funext fun t => S.transported_test hj he (x t)

theorem wire_source (c : ℕ) {j m : ℕ} (hj : j ≤ m) {g : Γ} (he : S.mark m g = S.mark m 1) (h : Γ) :
    (A.wireRow c j h).comp (A.wireAct c j g) = A.wireRow c j h :=
  AddMonoidHom.ext fun x => funext fun t => S.source_test hj he h (x t)

end Translates
end Action

end
end ZilberPink.DyadicOrbit
