import ZilberPink.ParallelPlate
import ZilberPink.BandRegionMove

/-!
# Separated one-dimensional centers on moving parallel curves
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
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}

open SheetReturns
variable [IrreducibleSpace X] {a : ℕ → A.offsets}

def Accessible (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p) (a : A.offsets) (z : Vec (n+1))
    (Q : Finset (JetRing ((n+1)+(n+1)))) (r : ℕ) : Set (Vec (n+1)) :=
  {v | JoinedIn (F.plate A a ∩ Locus.positive Q) z v ∧ closedBall v (Real.exp (-(r:ℝ))) ⊆ Locus.positive Q}

include D in
theorem exists_centers (hu : Tendsto u (I : Filter ℕ) atTop) (hQ : LowHeightList I u Q) (ht : Small I u (fun k => (a k).val))
    (hz : ∀ᶠ k in (I : Filter ℕ), z k ∈ F.plate A (a k) ∩ Locus.positive (Q k)) :
    ∃ (y : ℕ → Vec (n+1)) (N : MaximalSystem I u y) (r : ℕ → ℕ),
      (∀ i, Moderate I u 0 (fun k => y k i)) ∧ Gap I u 0 y ∧ dimension N.s = 1 ∧ Subpower I r u ∧
      (∀ᶠ k in (I : Filter ℕ), y k ∈ F.plate A (a k)) ∧
      ∀ κ > (0:ℝ), ∀ᶠ k in (I : Filter ℕ), ∀ (j : Fin (dimension N.s) ↪ Fin (n+1)) (T : N.FineSheet k j (fineRadius u κ k)),
        MapsTo T.lift (ball (y k ∘ j) (fineRadius u κ k)) (Accessible F A (a k) (z k) (Q k) (r k)) := by
  classical
  let U := fun k => F.plate A (a k) ∩ Locus.positive (Q k)
  have h (k) : ∃ v, z k ∈ U k → JoinedIn (U k) (z k) v ∧ ¬ IsAlgebraic ℚ (v 0) := by
    by_cases h : z k ∈ U k
    · unfold U at h ⊢
      rw [← F.affine_eq_plate A (a k)] at h ⊢
      obtain ⟨v,hv⟩ := (F.curve (A.line (a k))).planeModel.joined_transcendental (isOpen_positive _) h
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using h
  have hw' := hz.mono fun k h => hw k h
  have hn : ¬ Small I u w := by
    rintro ⟨_,_,hs⟩
    obtain ⟨k,h,J,hJ,_,hh,_⟩ := (hw'.and hs).exists
    letI := hJ
    exact h.2 ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hh 0⟩:J)).algHom J.val)
  obtain ⟨B⟩ := exists_maximalSystem hu w
  let Q' := fun k => insert (normTest F.pole) (Q k)
  have hQ' : LowHeightList I u Q' := low_insert hu (low_normTest hu (lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e)))) hQ
  have hw'' : ∀ᶠ k in (I : Filter ℕ), w k ∈ univ ∩ Locus.positive (Q' k) := by
    filter_upwards [hw'] with k h
    refine ⟨mem_univ _,fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff]
      exact ((D.equations _).mp h.1.target_mem.1.1).1
    exact h.1.target_mem.2 _ hp
  have ha : ArithmeticPiece Gaussian.field (univ : Set (Vec (n+1))) := by
    simpa using ArithmeticPiece.closed (fun _ : Unit => (0 : DiskMoments.FieldCover.Affine.Poly Gaussian.field (n+1)))
  obtain ⟨f,y,N,r,hy,_,hsm,hr,hsub,hh⟩ := B.exists_fine_region ha hu hQ' hw''
  have hd := D.prime_plate B hu ht (hw'.mono fun _ h => h.1.target_mem.1)
  have hl (κ : ℝ) (hk : 0 < κ) : ∀ᶠ k in (I : Filter ℕ),
      ∀ (j : Fin (dimension N.s) ↪ Fin (n+1)) (T : N.FineSheet k j (fineRadius u κ k)),
        MapsTo T.lift (ball (y k ∘ j) (fineRadius u κ k)) (Accessible F A (a k) (z k) (Q k) (r k)) := by
    filter_upwards [hh κ hk,hsub,hd,hw'] with k hh hs hd hw j T v hv
    have he : B.region k (insert (normTest f) (Q' k)) ⊆ U k := by
      intro t ht
      have hn := (hs.2 ht).2 _ (Finset.mem_insert_self ..)
      rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at hn
      exact ⟨hd _ ht.2 hn,fun p hp => (hs.2 ht).2 _ (Finset.mem_insert_of_mem hp)⟩
    obtain ⟨h₁,h₂⟩ := hh j T hv
    exact ⟨hw.1.trans (h₁.mono he),fun t ht p hp => h₂ ht _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)))⟩
  obtain ⟨j,hj⟩ := N.exists_fine_sheets ⟨le_rfl,hu⟩ hy.moderate hy.gap
  have hxy : ∀ᶠ k in (I : Filter ℕ), y k ∈ F.plate A (a k) := by
    filter_upwards [hl 1 zero_lt_one,hj 1 zero_lt_one] with k h ⟨T⟩
    have ht := h j T (mem_ball_self T.pos)
    rw [T.center] at ht
    exact ht.1.target_mem.1
  have hd := D.dimension_plate N hu ht hxy
  have hp := mt (N.dimension_zero_iff_small hu).mp (mt hsm hn)
  exact ⟨y,N,r,hy.moderate,hy.gap,by omega,hr,hxy,hl⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
