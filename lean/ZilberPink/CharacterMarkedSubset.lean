import ZilberPink.CharacterIncludedSites
import ZilberPink.CharacterRootComponent
import ZilberPink.CharacterDescent
import ZilberPink.DirichletIterationSign

/-!
# Uniform lifting with the prescribed mark of the line family
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System.Labels
variable {P : Finset ℂ} {n q s r k m : ℕ} {S : System P n} {b : S.graph} (L : S.Labels b s)
    (D : Family (S.Curve b) q)

/-- Include the moving basepoint among the controlled coordinates. -/
def MarkedSubset : Prop := ∀ x, insert (D.X x).w.val (D.X x).P ⊆ L.sites x

theorem marked_of_subset (h : L.MarkedSubset D) (hp : ∀ i, SmallEquation k (S.p i)) (x) :
    Marked P k (fieldHeight k) (S.toLine b x) (D.X x) := by
  have hh : 0 ≤ fieldHeight k := by unfold fieldHeight; positivity
  obtain ⟨hs,hg⟩ := L.data hp x
  exact ⟨fun y hy => (hs y (h x hy)).bounded hh,
    fun y hy z hz he => (hg y (h x hy) z (h x hz) he).bounded hh⟩

/-- At a single precision, only the marked parameter needs to be small.
No field is required to contain all roots of the specialized equations. -/
theorem fixed_of_markedSubset (h : L.MarkedSubset D) (hq : 0 < q) (hn : P.Nonempty) (hp : ∀ i, SmallEquation k (S.p i))
    {T : Finset ℂ} (hT : T.card ≤ k) (ht : ∀ z ∈ T, Clearing k k z) (hs : P ⊆ Equation.deleted S.p T)
    (hm : UniformAt (budget q r n k) m) (c : (D.sheets ℤ).Total)
    (hx : Clearing k k (S.toLine b c.proj).val)
    (hpos : Positive (D.X c.proj) r c.label) (hr : TraceOver (D.X c.proj) r c.label)
    (he : D.energy c r (D.start c) ≤ k) (hi : (D.energy c r (D.start c))⁻¹ ≤ k)
    (hf : D.stabilizer (D.reduced m c) = ⊤) :
    D.stabilizer c = ⊤ := by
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
  obtain ⟨H⟩ := D.branches_of_subset hc.continuous L.configuration
    (fun x _ hy => h x (Finset.mem_insert_of_mem hy)) hq
  have hw := D.reciprocalSign hc H c hpos
  have W := marked_parameter hn hz
  obtain ⟨hrf,hrc⟩ := (S.component b).2 (π c.proj)
  have hd := hrc.trans (S.order_le fun i => (hp i).1)
  obtain ⟨hK,hB⟩ := sufficient (q := q) (r := r) ha hd he hi
  have hQ := D.heightBound_of_equations c W hq (show 0 ≤ fieldHeight k by unfold fieldHeight; positivity)
    ((le_add_of_nonneg_right (Nat.cast_nonneg q)).trans hK) (L.marked_of_subset D h hp)
  have hD := D.degree_of_fixed (D.reduced m c) π hf
  obtain ⟨_,_,hg⟩ := hm _ P q r _ D π hc c _ W ⟨H⟩ hpos hr hrf hw hD.le hB hQ
  exact (D.stabilizer_eq m c hg.1).trans hf

end System.Labels
end Equation

end
end ZilberPink.Energy.Characters
