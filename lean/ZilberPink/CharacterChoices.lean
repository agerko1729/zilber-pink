import ZilberPink.CharacterAction
import ZilberPink.CharacterIndexPull

/-!
# Independence of the character stabilizer from the choice of local labels
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B A : Type} [TopologicalSpace B] {q : ℕ} {D E : Family B q}

def relabel (h : D.X = E.X) (b : (D.sheets A).Total) : (E.sheets A).Total :=
  ⟨b.proj,cast (congrArg (fun T : B → Plane => (T b.proj).G → A) h) b.label⟩

theorem relabel_reduced (h : D.X = E.X) (b : (D.sheets ℤ).Total) (m : ℕ) :
    relabel h (D.reduced m b) = E.reduced m (relabel h b) := by
  cases D
  cases E
  cases h
  rfl

variable [LocPathConnectedSpace B]

theorem stabilizer_relabel (h : D.X = E.X) (b : (D.sheets A).Total) :
    E.stabilizer (relabel h b) = D.stabilizer b := by
  rcases b with ⟨x,t⟩
  let t' := (relabel h (⟨x,t⟩ : (D.sheets A).Total)).label
  change E.stabilizer (⟨x,t'⟩ : (E.sheets A).Total) = D.stabilizer (⟨x,t⟩ : (D.sheets A).Total)
  ext a
  rw [E.mem_stabilizer,D.mem_stabilizer]
  cases D
  cases E
  cases h
  rfl

end Family
end
end ZilberPink.Energy.Characters
