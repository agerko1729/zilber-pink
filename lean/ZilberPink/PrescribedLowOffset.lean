import ZilberPink.PrescribedOffset
import ZilberPink.PrescribedPrime
import ZilberPink.AAZImage
import ZilberPink.ReachableTests

/-!
# Bounds for the presentation of prescribed slices
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ}
local instance prescribedLowOffsetSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

variable (a : ℕ → A.offsets) (J : ℕ → CoeffField) [∀ k, NumberField (J k)]
    (hE : ∀ k, D.E ≤ J k) (ha : ∀ k i, (a k).val i ∈ J k)

theorem low_curveAt (hu : Tendsto u (I : Filter ℕ) atTop) (ht : Small I u (fun k => (a k).val))
    (hd : Subpower I (fun k => finrank ℚ (J k)) u) :
    PrescribedCurve.Low I u (fun k => D.curveAt (a k) hF (J k) (hE k) (ha k)) := by
  classical
  obtain ⟨m,hm⟩ := D.curveAt_bound hF
  refine ⟨?_,lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e)),hd,m,.of_forall fun k => hm _ _ _ _⟩
  let q := fun k (i : Fin d) => F.shift A i.succ - C ((a k).val i)
  have hq : ∀ i, LowHeight I u (fun k => q k i) := fun i =>
    (lowHeight_const hu (fun e => D.algebraic_of_mem (D.shift i.succ e))).sub (ht.coeff i) hu
  have h (R : Finset (Pol (n+1))) : R ⊆ D.D → LowHeightList I u (fun k => R ∪ Finset.univ.image (q k)) := by
    induction R using Finset.induction_on with
    | empty => intro _; simpa only [Finset.empty_union] using lowHeightList_image hu q hq
    | @insert p R _ ih =>
      intro hp
      simp only [Finset.insert_union]
      exact low_insert hu (lowHeight_const hu (fun e => D.algebraic_of_mem (D.coeff p (hp (Finset.mem_insert_self ..)) e)))
        (ih fun _ h => hp (Finset.mem_insert_of_mem h))
  exact low_insert hu (lowHeight_const hu (fun e => D.algebraic_of_mem (D.shift 0 e))) (h D.D (fun _ ht => ht))

omit [IrreducibleSpace X] in
theorem field_of_offset {b : ℕ} {t : Vec d} (h : ArithmeticCost t b b) :
    ∃ J : CoeffField, NumberField J ∧ D.E ≤ J ∧ (∀ i, t i ∈ J) ∧ finrank ℚ J ≤ finrank ℚ D.E * b := by
  obtain ⟨J,hJ,_,ht,hd,_⟩ := h
  letI := hJ
  exact ⟨D.E ⊔ J,NumberField.of_module_finite ℚ _,le_sup_left,fun i => (le_sup_right : J ≤ D.E ⊔ J) (ht i),
    (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul_left _ hd)⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
