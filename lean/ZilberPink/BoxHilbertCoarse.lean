import ZilberPink.BoxHilbertUniform
import ZilberPink.BoxHilbertBand

/-!
# Uniform subpower coarse returns

The height bound for the projected lift and the inverse packet mass
per sheet are uniform in the finite cover. The field degree of the
returned point and the heights of the auxiliary coordinates have no
such bound.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

namespace CoarseBox

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {r D : ℕ}
  (B : N.CoarseBox j a r D) {E : CoeffField} [NumberField E] {P : PrimeChart.Spec q} {π : Fin n → Fin q}
  {b : ℕ} {ι : Type} {T : ι → Set (Vec q)} {p : BoxHilbert.Poly E (dimension N.s)}

theorem near_lift {z} (hz : z ∈ ball (x a ∘ j) B.radius) : dist (B.sheet.lift z) (x a) ≤ Real.exp (-(r:ℝ)) :=
  (B.sheet.displacement hz).trans B.near

theorem returns (hE : B.field ≤ E) (hp : p ≠ 0)
    (hs : B.sheet.Sheets E P π (ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p) T b) (i₀ : ι) :
    let U := ball (x a ∘ j) B.radius ∩ BoxHilbert.avoids p
    ∃ (A : Point E q) (d : ℕ), A.val ∈ PrimeChart.locus P ∩ B.sheet.liftedHits π T i₀ ∧ A.val ∘ π ∘ j ∈ U ∧
      dist (A.val ∘ π) (x a) ≤ Real.exp (-(r:ℝ)) ∧ ArithmeticCost (A.val ∘ π) d (D*(5*D+14)) ∧
      ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (i : ι),
        1 ≤ A.mass hK {v ∈ B.sheet.liftedHits π T i | v ∘ π ∘ j ∈ U} * (Module.finrank ℚ E * (b*D) : ℕ) := by
  obtain ⟨A,hA,hπ,hc,hm⟩ := hs.returns (B.gaussian.trans hE) hp B.fits B.size (B.controls E hE) i₀
  obtain ⟨J,hJ,hj,hy,_,hh⟩ := B.lift A.field (A.val ∘ π) (hs.maps _ hA.1) hπ.1
    (fun i => (A.coord (π (j i))).property)
  letI := hJ
  have hd : B.cost * (1+(5*B.digits+13)) ≤ D*(5*D+14) := Nat.mul_le_mul B.cost_le (by have := B.digits_le; omega)
  refine ⟨A,Module.finrank ℚ J,hA,hπ,?_,?_,?_⟩
  · rw [hA.2.2]
    exact B.near_lift hπ.1
  · refine ⟨J,hJ,B.gaussian.trans (hE.trans (A.level.trans hj)),hy,le_rfl,fun K _ hle v hv i => ?_⟩
    refine (hh K hle v hv (5*B.digits+13) ?_ i).mono hd
    intro k
    have he : v (j k) = A.extend (hj.trans hle) (π (j k)) := Subtype.ext (congrFun hv (j k))
    rw [he]
    exact hc K (hj.trans hle) k
  intro K hK hle i
  letI := hK
  refine (hm K hle i).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ B.support_le))) ?_)
  unfold Point.mass LineApprox.mass
  positivity

end CoarseBox
end
end ZilberPink.Precision.Locus.MaximalSystem
