import ZilberPink.SheetReturnsBranch
import ZilberPink.BoxHilbertCoarse

/-!
# Subpower returns to the actual sheets of a finite covering
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n}
    {π : Fin n → Fin q} {b : ℕ} {E : CoeffField} {P : PrimeChart.Spec q}
variable {r D : ℕ} (B : N.CoarseBox j a r D) [NumberField E] {p : BoxHilbert.Poly E (dimension N.s)}

theorem CoarseBox.returns_of_covering (C : CoordinateCover π b)
    (hb : Set.MapsTo B.sheet.lift (ball (x a ∘ j) B.radius) C.base)
    (hc : C.Presented E P) (hE : B.field ≤ E) (hp : p ≠ 0)
    (hm : ∀ v ∈ PrimeChart.locus P, v ∘ π ∈ PrimeChart.locus (N.prime a)) (i₀ : B.sheet.labels C hb) :
    let U := ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p
    let T := B.sheet.sheets C hb
    ∃ (A : Point E q) (d : ℕ), A.val ∈ PrimeChart.locus P ∩ B.sheet.liftedHits π T i₀ ∧ A.val ∘ π ∘ j ∈ U ∧
      dist (A.val ∘ π) (x a) ≤ Real.exp (-(r:ℝ)) ∧ ArithmeticCost (A.val ∘ π) d (D*(5*D+14)) ∧
      ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (i : B.sheet.labels C hb),
        1 ≤ A.mass hK {v ∈ B.sheet.liftedHits π T i | v ∘ π ∘ j ∈ U} * (Module.finrank ℚ E * (b*D) : ℕ) := by
  let U := ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p
  obtain ⟨W,h⟩ := B.sheet.of_covering C hb hc hm (U:=U) Set.inter_subset_left
  exact B.returns hE hp h.sheets i₀

end
end ZilberPink.Precision.Locus.MaximalSystem
