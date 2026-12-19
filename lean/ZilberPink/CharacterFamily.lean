import ZilberPink.CharacterChange
import ZilberPink.MotionBumpGerm

/-!
# A pointed family of punctured planes
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut

variable {B : Type*} [TopologicalSpace B] {q : ℕ}

/-- A pointed family of punctured planes. The labels are local.
A new chart can permute them. -/
structure Family (B : Type*) [TopologicalSpace B] (q : ℕ) where
  X : B → Plane
  basepoint : Continuous (fun x => (X x).w.val)
  sites : B → (Fin q ↪ ℂ)
  cover : ∀ x, range (sites x) = (X x).P
  branch : B → B → Fin q → ℂ
  center : ∀ x, branch x x = sites x
  local_branch : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (branch x) y ∧ range (branch x y) = (X y).P

namespace Family

variable (D : Family B q)

def marked (x y : B) : Option (Fin q) → ℂ
  | none => (D.X y).w
  | some i => D.branch x y i

theorem marked_injective (x : B) : Injective (D.marked x x) := by
  have hd (i : Fin q) : (D.X x).w.val ≠ D.sites x i := by
    have h : (D.X x).w.val ∉ ((D.X x).P : Set ℂ) := (D.X x).w.2
    rw [← D.cover] at h
    exact fun he => h ⟨i,he.symm⟩
  rintro (_|i) (_|j) he <;> simp only [marked,D.center] at he
  · rfl
  · exact (hd j he).elim
  · exact (hd i he.symm).elim
  · exact congrArg some ((D.sites x).injective he)

theorem continuousAt_marked (x : B) : ContinuousAt (D.marked x) x := by
  apply continuousAt_pi.mpr
  rintro (_|i)
  · exact D.basepoint.continuousAt
  exact (continuousAt_pi.mp ((D.local_branch x).self_of_nhds.1)) i

theorem maps (x y : B) (g : ℂ ≃ₜ ℂ) (he : ∀ i, g (D.sites x i) = D.branch x y i)
    (hc : range (D.branch x y) = (D.X y).P) :
    g '' punctured (D.X x).P = punctured (D.X y).P := by
  change g '' ((D.X x).P : Set ℂ)ᶜ = ((D.X y).P : Set ℂ)ᶜ
  rw [image_compl_eq g.bijective,← D.cover,← range_comp,show g ∘ D.sites x = D.branch x y from funext he,hc]

end Family

end
end ZilberPink.Energy.Characters
