import ZilberPink.OrbitComponentCoarse
import ZilberPink.OrbitComponentPath

/-!
# Coarse packets on all sheets continued from a designated lift
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns Set
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n}
    {π : Fin n → Fin q} {b : ℕ} {E : CoeffField}
variable {r D : ℕ} (B : N.CoarseBox j a r D) [NumberField E]

namespace CoarseBox
variable (C : CoordinateCover π b) (hb : MapsTo B.sheet.lift (ball (x a ∘ j) B.radius) C.base)

def window (p : BoxHilbert.Poly E (dimension N.s)) (i : B.sheet.labels C hb) : Set (Vec q) :=
  {v ∈ B.sheet.liftedHits π (B.sheet.sheets C hb) i | v ∘ π ∘ j ∈ ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p}

/-- Every marked sheet continued inside the specified region can be the
designated sheet. One algebraic point gives the mass bound on all of them. -/
def JoinedPackets (S T : Set (Vec n)) (z : C.total) (p : BoxHilbert.Poly E (dimension N.s)) : Prop :=
  let labels := {i : B.sheet.labels C hb | JoinedIn (C.above S) z.val (B.sheet.atCenter hb i).val}
  labels.Nonempty ∧
  (∀ i ∈ labels, ∀ v ∈ B.window C hb p i, v ∘ π ∈ T ∧ JoinedIn (C.above S) z.val v) ∧
  ∀ i ∈ labels, ∃ (A : Point E q) (d : ℕ), A.val ∈ B.window C hb p i ∧
    dist (A.val ∘ π) (x a) ≤ Real.exp (-(r:ℝ)) ∧ ArithmeticCost (A.val ∘ π) d (D*(5*D+14)) ∧
    ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (k : B.sheet.labels C hb), k ∈ labels →
      1 ≤ A.mass hK (B.window C hb p k) * (Module.finrank ℚ E * (b*D) : ℕ)

theorem returns_joined [PreconnectedSpace C.base]
    (hc : ArithmeticPiece E C.total) (hr : ∀ y ∈ C.base, ∃ d, ComplexGerms.RegularAt C.base y d)
    (hE : Gaussian.field ≤ E) (hm : C.base ⊆ PrimeChart.locus (N.prime a))
    {S T : Set (Vec n)} (hs : S ⊆ C.base) (ht : T ⊆ S)
    (h : MapsTo B.sheet.lift (ball (x a ∘ j) B.radius) T) (z : C.total) (hz : JoinedIn S (z.val ∘ π) (x a))
    {p : BoxHilbert.Poly E (dimension N.s)} (hp : p ≠ 0) : B.JoinedPackets C hb S T z p := by
  have hm' : C.base ⊆ Affine.relClosure B.field (PrimeChart.locus (N.prime a)) := fun v hv p hp => hp v (hm hv)
  refine ⟨B.sheet.exists_joined_label hb hs hz,fun i hi v hv => ?_,fun i hi => ?_⟩
  · exact ⟨hv.1.2.symm ▸ h hv.2.1,hi.trans (B.sheet.joined_sheet hb (fun _ h' => ht (h h')) i hv.1.1)⟩
  obtain ⟨A,d,hA,hπ,hd,hcost,ha⟩ := B.returns_component C hb hc hr hE hp hm' i
  exact ⟨A,d,⟨hA,hπ⟩,hd,hcost,fun K _ hK k hk => ha _ hK k (B.sheet.mem_of_joinedIn hb hc hr i k hi hk)⟩

end CoarseBox
end
end ZilberPink.Precision.Locus.MaximalSystem
