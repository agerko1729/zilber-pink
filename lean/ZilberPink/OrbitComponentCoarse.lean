import ZilberPink.OrbitComponentLabels
import ZilberPink.OrbitPacketsCoarse

/-!
# Coarse returns for the arithmetic component of a designated lift
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n}
    {π : Fin n → Fin q} {b : ℕ} {E : CoeffField}
variable {r D : ℕ} (B : N.CoarseBox j a r D) [NumberField E] {p : BoxHilbert.Poly E (dimension N.s)}

theorem CoarseBox.returns_component (C : CoordinateCover π b) [PreconnectedSpace C.base]
    (hb : Set.MapsTo B.sheet.lift (ball (x a ∘ j) B.radius) C.base)
    (hc : ArithmeticPiece E C.total) (hr : ∀ y ∈ C.base, ∃ d, ComplexGerms.RegularAt C.base y d)
     (hE : Gaussian.field ≤ E) (hp : p ≠ 0)
    (hm : C.base ⊆ Affine.relClosure B.field (PrimeChart.locus (N.prime a))) (i₀ : B.sheet.labels C hb) :
    let U := ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p
    let T := B.sheet.sheets C hb
    ∃ (A : Point E q) (d : ℕ), A.val ∈ B.sheet.liftedHits π T i₀ ∧ A.val ∘ π ∘ j ∈ U ∧
      dist (A.val ∘ π) (x a) ≤ Real.exp (-(r:ℝ)) ∧ ArithmeticCost (A.val ∘ π) d (D*(5*D+14)) ∧
      ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (i : B.sheet.labels C hb),
        i ∈ B.sheet.arithmeticLabels hb E i₀ →
        1 ≤ A.mass hK {v ∈ B.sheet.liftedHits π T i | v ∘ π ∘ j ∈ U} * (Module.finrank ℚ E * (b*D) : ℕ) := by
  obtain ⟨D',P,hc,_,hl⟩ := B.sheet.exists_component hb hc hr i₀
  have ht (t : B.sheet.labels C hb) (h : t ∈ B.sheet.arithmeticLabels hb E i₀) :
      ∃ k : B.sheet.labels D'.cover hb, B.sheet.liftedHits π (B.sheet.sheets D'.cover hb) k =
        B.sheet.liftedHits π (B.sheet.sheets C hb) t := by
    obtain ⟨k,hk⟩ := hl _ h
    exact ⟨k,by unfold FineSheet.liftedHits; rw [hk]⟩
  obtain ⟨k,hk⟩ := ht i₀ rfl
  obtain ⟨A,d,hA,hπ,hd,hcost,h⟩ := B.returns_overField D'.cover hb hc hE hp hm k
  refine ⟨A,d,hk ▸ hA.2,hπ,hd,hcost,fun K _ hK i hi => ?_⟩
  obtain ⟨t,he⟩ := ht i hi
  rw [← he]
  exact h K hK t

end
end ZilberPink.Precision.Locus.MaximalSystem
