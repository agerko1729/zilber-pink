import ZilberPink.ParallelChart
import ZilberPink.RegionNearBox

/-!
# Uniform monodromy return disks in each original projective chart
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

open DiskMoments DiskMoments.FieldCover SheetReturns
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    (hs : M.Smooth)
local instance (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

def ChartBudget (ε τ : ℝ) (k : ℕ) : Prop :=
  ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
    ∀ Q : Finset (JetRing (n+n)), (∀ f ∈ Q, f ∈ tests (Fin (n+n)) b) →
      ∀ x, M.rep x F.j ≠ 0 → M.chart F.j x ∈ Locus.positive Q → D.ChartDisk hF hs k ε τ Q x

variable {D hF hs}

theorem ChartBudget.nearby {ε τ : ℝ} {k b : ℕ} (h : D.ChartBudget hF hs ε τ k)
    (hb : ((finrank ℚ Gaussian.field + 3*(b+3)+1 : ℕ):ℝ) ≤ (k:ℝ)^ε)
    {P : Finset (JetRing (n+n))} (hP : ∀ p ∈ P, p ∈ tests (Fin (n+n)) b)
    {x : X} (hi : M.rep x F.j ≠ 0) (hx : M.chart F.j x ∈ Locus.positive P) (hn : ‖M.chart F.j x‖ ≤ (2:ℝ)^b) :
    ∃ Q, Locus.positive Q ⊆ Locus.positive P ∩ ball (M.chart F.j x) ((2:ℝ)^b)⁻¹ ∧ D.ChartDisk hF hs k ε τ Q x := by
  obtain ⟨Q,hQ,hsub,ht⟩ := RegionNear.exists_region b (M.chart F.j x) hn hx hP
  exact ⟨Q,hsub,h _ hb Q ht x hi hQ⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

namespace ZilberPink.Coordinates.ProjectiveModel

open PathCover

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X] {n : ℕ}
    {M : ProjectiveModel X n} (hM : M.StableOverAlgebraics) (hs : M.Smooth)

theorem StableOverAlgebraics.exists_chart_bandDisks {j : Fin n} (hj : ∃ x, M.rep x j ≠ 0) :
    ∃ (d : ℕ) (F : M.CoverProjection (d+1)) (hF : F.Arithmetic hM) (A : ParallelSlices F.p)
      (D : F.ParallelField A), F.j = j ∧
        ∀ τ : ℝ, 0 < τ → ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, D.ChartBudget hF hs ε τ k := by
  obtain ⟨x,hx⟩ := hj
  obtain ⟨d,F,he,hF⟩ := hM.exists_coverProjection_in_chart hx
  cases d with
  | zero =>
    obtain ⟨x,y,hxy⟩ := exists_pair_ne X
    exact (hxy ((M.subsingleton_of_coverProjection_zero F).elim x y)).elim
  | succ d =>
    obtain ⟨A⟩ := exists_parallelSlices F.ne_zero
    obtain ⟨D⟩ := hF.exists_parallelField A
    exact ⟨d,F,hF,A,D,he,fun _ hτ => D.uniform_chartDisk hF hs hτ⟩

end ZilberPink.Coordinates.ProjectiveModel
