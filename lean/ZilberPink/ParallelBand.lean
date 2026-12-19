import ZilberPink.ParallelUniform
import ZilberPink.RegionDepthAmbient

/-!
# Monodromy bands of the original smooth model on moving return disks

A slice passing through the prescribed relative region is chosen
before the variation and the requested band action.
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
open DiskMoments DiskMoments.FieldCover SheetReturns
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {y : ℕ → Vec (n+1)}
local instance (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

variable (hs : M.Smooth)

def HasBandDisk (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((n+1)+(n+1)))) (z : Vec (n+1)) : Prop :=
  ∃ (B : D.Mark) (b : ℕ), ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
    JoinedIn (range (F.position A) ∩ Locus.positive Q) z B.center ∧
      SurjectiveCurve.Arithmetic.BandDisk hs hM (B.arithmetic_curve hF hs) k ε τ Q B.center

theorem hasBandDisk_of_hasDisk {k : ℕ} {ε τ : ℝ} {Q : Finset (JetRing ((n+1)+(n+1)))} {z : Vec (n+1)}
    (hk : 1 ≤ k) (h : D.HasDisk hF k ε τ Q z) : D.HasBandDisk hF hs k ε τ Q z := by
  obtain ⟨B,b,hb,hsize,hdeg,hjump,h⟩ := h
  refine ⟨B,b,hb,hsize,hdeg,hjump,?_⟩
  exact (B.arithmetic_curve hF hs).bandDisk_of_returnDisk hs hk h

theorem uniform_bandDisk {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
      ∀ z ∈ range (F.position A) ∩ Locus.positive Q, D.HasBandDisk hF hs k ε τ Q z := by
  obtain ⟨ε,k₀,he,hk,h⟩ := D.uniform_disk hF hτ
  exact ⟨ε,k₀,he,hk,fun k hk' b hb Q hQ z hz =>
    D.hasBandDisk_of_hasDisk hF hs (hk.trans hk') (h k hk' b hb Q hQ z hz)⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

namespace ZilberPink.Coordinates.ProjectiveModel

open PathCover Set Precision Locus Separation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X] {n : ℕ}
    {M : ProjectiveModel X n} (hM : M.StableOverAlgebraics) (hs : M.Smooth)

theorem StableOverAlgebraics.exists_parallel_bandDisks :
    ∃ (d : ℕ) (F : M.CoverProjection (d+1)) (hF : F.Arithmetic hM) (A : ParallelSlices F.p)
      (D : F.ParallelField A),
      ∀ τ : ℝ, 0 < τ → ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
        ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
        ∀ z ∈ range (F.position A) ∩ Locus.positive Q, D.HasBandDisk hF hs k ε τ Q z := by
  obtain ⟨d,F,hF⟩ := hM.exists_coverProjection
  cases d with
  | zero =>
    obtain ⟨x,y,hxy⟩ := exists_pair_ne X
    exact (hxy ((M.subsingleton_of_coverProjection_zero F).elim x y)).elim
  | succ d =>
    obtain ⟨A⟩ := exists_parallelSlices F.ne_zero
    obtain ⟨D⟩ := hF.exists_parallelField A
    exact ⟨d,F,hF,A,D,fun _ hτ => D.uniform_bandDisk hF hs hτ⟩

end ZilberPink.Coordinates.ProjectiveModel
