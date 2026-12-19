import ZilberPink.CharacterRootComponent

/-!
# Asymptotic lifting for small systems of simultaneous equations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System.Labels
variable {P : Finset ℂ} {n q : ℕ} {S : System P n} {b : S.graph}
    (L : S.Labels b q) (c : (L.family.sheets ℤ).Total)

/-- Arithmetic bounds at the initial point and on the equations.
There is no bound on the field of the entire simultaneous tuple. -/
structure SmallTest (r k : ℕ) : Prop where
  nonempty : P.Nonempty
  small : ∀ i, SmallEquation k (S.p i)
  extra : ∃ T : Finset ℂ, T.card ≤ k ∧ (∀ z ∈ T, Clearing k k z) ∧ P ⊆ Equation.deleted S.p T
  parameter : Clearing k k (S.toLine b c.proj).val
  positive : Positive (L.family.X c.proj) r c.label
  integral : TraceOver (L.family.X c.proj) r c.label
  initial : L.family.energy c r (L.family.start c) ≤ k
  inverse : (L.family.energy c r (L.family.start c))⁻¹ ≤ k

def branches (hq : 0 < q) : L.family.Branches (S.toLine b) :=
  L.configuration.holomorphic (S.component b).1.continuous hq

theorem fixed_of_solutions {m r k : ℕ} (hq : 0 < q) (hm : UniformAt (budget q r n k) m)
    (a : L.SmallTest c r k) (hs : L.family.HasRoundSolutions (L.branches hq) c r)
    (hf : L.family.stabilizer (L.family.reduced m c) = ⊤) : L.family.stabilizer c = ⊤ := by
  obtain ⟨T,hT,ht,he⟩ := a.extra
  exact L.fixed hq a.nonempty a.small hT ht he hm c a.parameter a.positive a.integral a.initial a.inverse hf
    (L.family.sign_of_round_solutions (S.component b).1 (L.branches hq) c a.positive hs)

end System.Labels
theorem eventually_fixed {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total), L.SmallTest c r (k i) →
      L.family.HasRoundSolutions (L.branches hq) c r →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  filter_upwards [eventual_budget q r n hu hk] with i hi P S b L c ha hs hf
  exact L.fixed_of_solutions c hq hi ha hs hf

end Equation
end
end ZilberPink.Energy.Characters
