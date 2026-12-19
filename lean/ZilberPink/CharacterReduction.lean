import ZilberPink.CharacterSystem

/-!
# Continuity of reduction and preservation of path reachability
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable {A A' : Type*} (f : A → A')

namespace Family

def mapRaw : (D.sheets A).Total → (D.sheets A').Total :=
  (D.sheets A).lift (D.sheets A') (fun _ χ => f ∘ χ)

theorem continuous_mapRaw : Continuous (D.mapRaw f) :=
  (D.sheets A).continuous_lift _ _ (fun _ _ _ _ _ => rfl)

variable [LocPathConnectedSpace B] (b : (D.sheets A).Total)

def mapLabel (x : B) (u : (D.sheets A).reached b x) :
    (D.sheets A').reached (D.mapRaw f b) x :=
  ⟨f ∘ u.val,⟨u.2.some.map (D.continuous_mapRaw f)⟩⟩

def mapSystem : (D.system b).Total → (D.system (D.mapRaw f b)).Total :=
  (D.system b).lift _ (D.mapLabel f b)

theorem continuous_mapSystem : Continuous (D.mapSystem f b) :=
  (D.system b).continuous_lift _ _ (fun _ _ _ _ _ => Subtype.ext rfl)

variable (m : ℕ) (b₀ : (D.sheets ℤ).Total)

def reduced := D.mapRaw (fun z : ℤ => (z:ZMod (2^m))) b₀
def reduce : (D.system b₀).Total → (D.system (D.reduced m b₀)).Total :=
  D.mapSystem (fun z : ℤ => (z:ZMod (2^m))) b₀

theorem continuous_reduce : Continuous (D.reduce m b₀) := D.continuous_mapSystem _ _

end Family

end
end ZilberPink.Energy.Characters
