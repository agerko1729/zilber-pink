import ZilberPink.ParameterGapSystem
import ZilberPink.ParameterSmallBudget
import ZilberPink.DirichletCriterionFamily

/-!
# Lifting a fixed residue trace on the component cut out by small equations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System.Labels
variable {P : Finset ℂ} {n q r k m : ℕ} {S : System P n} {b : S.graph} (L : S.Labels b q)

def family := L.configuration.family (S.component b).1.continuous

/-- At a single precision, only the marked parameter needs to be small.
No field is required to contain all roots of the specialized equations. -/
theorem fixed (hq : 0 < q) (hn : P.Nonempty) (hp : ∀ i, SmallEquation k (S.p i))
    {T : Finset ℂ} (hT : T.card ≤ k) (ht : ∀ z ∈ T, Clearing k k z) (hs : P ⊆ Equation.deleted S.p T)
    (hm : UniformAt (budget q r n k) m) (c : (L.family.sheets ℤ).Total)
    (hx : Clearing k k (S.toLine b c.proj).val)
    (hpos : Positive (L.family.X c.proj) r c.label) (hr : TraceOver (L.family.X c.proj) r c.label)
    (he : L.family.energy c r (L.family.start c) ≤ k) (hi : (L.family.energy c r (L.family.start c))⁻¹ ≤ k)
    (hf : L.family.stabilizer (L.family.reduced m c) = ⊤)
    (hw : ReciprocalSign (L.family.atlas c (S.toLine b) (S.component b).1) (L.family.energy c r)) :
    L.family.stabilizer c = ⊤ := by
  let D := L.family
  let π := S.toLine b
  let hc := (S.component b).1
  obtain ⟨hcard,hv⟩ := deleted_bound hp ht
  have ha : P.card ≤ sizeBound n k :=
    (Finset.card_le_card hs).trans (hcard.trans (Nat.add_le_add_right hT _))
  have hz : ∀ z ∈ insert (π c.proj).val P, Clearing (branchCost k) (branchCost k) z := by
    intro z hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · have hk : k ≤ branchCost k := by unfold branchCost; omega
      exact hx.mono hk hk
    exact hv z (hs hh)
  let H := L.configuration.holomorphic hc.continuous hq
  have W := marked_parameter hn hz
  obtain ⟨hrf,hrc⟩ := (S.component b).2 (π c.proj)
  have hd := hrc.trans (S.order_le fun i => (hp i).1)
  obtain ⟨hK,hB⟩ := sufficient (q := q) (r := r) ha hd he hi
  have hQ := L.configuration.height hc.continuous c W hq (show 0 ≤ fieldHeight k by unfold fieldHeight; positivity)
    hK (L.data hp)
  have hD := D.degree_of_fixed (D.reduced m c) π hf
  obtain ⟨_,_,hg⟩ := hm _ P q r _ D π hc c _ W ⟨H⟩ hpos hr hrf hw hD.le hB hQ
  exact (D.stabilizer_eq m c hg.1).trans hf

end System.Labels
end Equation
end
end ZilberPink.Energy.Characters
