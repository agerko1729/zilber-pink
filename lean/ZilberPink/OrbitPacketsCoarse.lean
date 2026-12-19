import ZilberPink.OrbitPacketsLabels
import ZilberPink.OrbitPacketsBall
import ZilberPink.SheetReturnsCoarse

/-!
# Coarse returns for an integral affine cover over a number field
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

theorem CoarseBox.returns_overField (C : CoordinateCover π b)
    (hb : Set.MapsTo B.sheet.lift (ball (x a ∘ j) B.radius) C.base)
    (hc : C.OverField E P) (hE : Gaussian.field ≤ E) (hp : p ≠ 0)
    (hm : C.base ⊆ Affine.relClosure B.field (PrimeChart.locus (N.prime a))) (i₀ : B.sheet.labels C hb) :
    let U := ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p
    let T := B.sheet.sheets C hb
    ∃ (A : Point E q) (d : ℕ), A.val ∈ Affine.Zeros E P ∩ B.sheet.liftedHits π T i₀ ∧ A.val ∘ π ∘ j ∈ U ∧
      dist (A.val ∘ π) (x a) ≤ Real.exp (-(r:ℝ)) ∧ ArithmeticCost (A.val ∘ π) d (D*(5*D+14)) ∧
      ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (i : B.sheet.labels C hb),
        1 ≤ A.mass hK {v ∈ B.sheet.liftedHits π T i | v ∘ π ∘ j ∈ U} * (Module.finrank ℚ E * (b*D) : ℕ) := by
  let U := ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p
  have hlo (i : B.sheet.labels C hb) (z) (hz : z ∈ U) :
      ∃ v ∈ Affine.Zeros E P ∩ B.sheet.liftedHits π (B.sheet.sheets C hb) i, v ∘ π ∘ j = z :=
    B.sheet.label_lifts hb hc i hz.1
  have hs := (B.controls B.field le_rfl).coverControl B.sheet hm
  obtain ⟨A,hA,hπ,hhgt,hmass⟩ := BoxHilbert.ball_returns_zeros P (π ∘ j) hE hp B.fits B.size
    (b*B.support) (fun _ hz => hs.count hc hz.1) _ (hlo i₀)
  have hmap : A.val ∘ π ∈ PrimeChart.locus (N.prime a) := by
    rw [hA.2.2]
    exact B.sheet.mem_locus hπ.1
  obtain ⟨J,hJ,hj,hy,_,hh⟩ := B.lift A.field (A.val ∘ π) hmap hπ.1
    (fun i => (A.coord (π (j i))).property)
  letI := hJ
  have hd : B.cost * (1+(5*B.digits+13)) ≤ D*(5*D+14) := Nat.mul_le_mul B.cost_le (by have := B.digits_le; omega)
  refine ⟨A,Module.finrank ℚ J,hA,hπ,?_,?_,?_⟩
  · rw [hA.2.2]
    exact B.near_lift hπ.1
  · refine ⟨J,hJ,hE.trans (A.level.trans hj),hy,le_rfl,fun K _ hle v hv i => ?_⟩
    refine (hh K hle v hv (5*B.digits+13) ?_ i).mono hd
    intro k
    have he : v (j k) = A.extend (hj.trans hle) (π (j k)) := Subtype.ext (congrFun hv (j k))
    rw [he]
    exact hhgt K (hj.trans hle) k
  intro K hK hle i
  letI := hK
  refine (hmass K hle _ (hlo i)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ B.support_le))) ?_)
  unfold Point.mass LineApprox.mass
  positivity

end
end ZilberPink.Precision.Locus.MaximalSystem
