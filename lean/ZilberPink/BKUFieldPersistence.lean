import ZilberPink.BKUFieldFailure

/-!
# First-order persistence of linear relations implies persistence to all orders
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Function Set Filter
open scoped Topology
noncomputable section

open CovariantRow
variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x s} {V : Variation M r}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hM L)
    {u : Vec r}

/-- All rows are regular expressions in the arithmetic base tuple.
The neighborhood may depend on the row. -/
def LinearPersistence (u : Vec r) : Prop :=
  ∀ b : Vec P.d → Vec r, Regular P.C b → Equation.pair b (D.transported P u) 0 = 0 →
    ∀ᶠ t in 𝓝 0, Equation.pair b (D.transported P u) t = 0

theorem linearPersistence_iff : D.LinearPersistence P u ↔ ¬ D.LinearFailure P u := by
  constructor
  · rintro h ⟨i,p,h₀,hd⟩
    let b := fun t j => Specialization.value (P.C.g t) (p j)
    have hb : Regular P.C b := fun j => RegularOverAlgebraics.polynomial (p j)
    have he := along_congr (h b hb h₀) i
    apply hd
    exact he.self_of_nhds.trans (by simp [along])
  intro h b hb h₀
  by_contra hn
  obtain ⟨l,i,_,h₁,hd⟩ := Equation.crossing hb (D.solves_transported P u) h₀ hn
  exact h ⟨i,FieldLinear.exists_polynomial P.C.analytic (D.solves_transported P u).1
    ((D.fieldEquation P).regular_word hb l) h₁ hd⟩
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
