import ZilberPink.ParallelBand
import ZilberPink.ParallelChanged
import ZilberPink.ParallelTail
import ZilberPink.ParallelPaths

/-!
# Return disks reachable from any point of the original affine chart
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

def ChartDisk (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing (n+n))) (x : X) : Prop :=
  ∃ (B : D.Mark) (b : ℕ), ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
    let T := projectTests (Fin.succEmb n) Q
    JoinedIn (F.chartRegion (Locus.positive Q)) (M.point x) (M.point B.x.val) ∧
    (∀ v, JoinedIn (B.G.planeModel.F.affine ∩ Locus.positive T) B.center v →
      JoinedIn (F.chartRegion (Locus.positive Q)) (M.point x) (F.ambient A v)) ∧
    (B.arithmetic hF).ReturnDisk B.point_arithmetic k ε τ T B.center ∧
      SurjectiveCurve.Arithmetic.BandDisk hs hM (B.arithmetic_curve hF hs) k ε τ T B.center ∧
      SurjectiveCurve.Arithmetic.ChangedBandDisk hs hM (B.arithmetic_curve hF hs) k ε τ T B.center

omit [IrreducibleSpace X] in
theorem Mark.ambient_center {D : F.ParallelField A} (B : D.Mark) : F.ambient A B.center = M.point B.x.val := by
  change F.ambient A (B.G.planeModel.F.pos (B.N.point B.x)) = _
  rw [F.position_into A B.a,F.ambient_position]
  rfl

theorem uniform_chartDisk {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing (n+n)), (∀ f ∈ Q, f ∈ tests (Fin (n+n)) b) →
      ∀ x, M.rep x F.j ≠ 0 → M.chart F.j x ∈ Locus.positive Q → D.ChartDisk hF hs k ε τ Q x := by
  obtain ⟨ε,k₀,he,hk,h⟩ := D.uniform_disk hF hτ
  refine ⟨ε,k₀,he,hk,fun k hk' b hb Q hQ x hx hpos => ?_⟩
  let T := projectTests (Fin.succEmb n) Q
  let W := range (F.position A) ∩ Locus.positive T
  obtain ⟨v,hv⟩ := F.joined_region (isOpen_positive Q) (x:=x) ⟨hx,hpos⟩
  have hw : F.position A v ∈ W :=
    ⟨mem_range_self _,(positive_projectTests (Fin.succEmb n) Q (F.position A v)).mpr hv.target_mem.2⟩
  obtain ⟨B,d,hd,hsize,hdeg,hh,hr⟩ := h k hk' b hb T (projectTests_cost _ hQ) _ hw
  have hpath {z} (hp : JoinedIn W (F.position A v) z) :
      JoinedIn (F.chartRegion (Locus.positive Q)) (M.point x) (F.ambient A z) := by
    have he := F.ambient_joined A (W:=W) inter_subset_left (V:=Locus.positive Q)
      (fun t ht => (positive_projectTests (Fin.succEmb n) Q t).mp ht.2) hp
    rw [F.ambient_position] at he
    exact hv.trans he
  refine ⟨B,d,hd,hsize,hdeg,B.ambient_center ▸ hpath hh,?_,hr,
    (B.arithmetic_curve hF hs).bandDisk_of_returnDisk hs (hk.trans hk') hr,
    (B.arithmetic_curve hF hs).changedBandDisk_of_returnDisk hs (hk.trans hk') hr⟩
  intro w hw
  apply hpath (hh.trans (hw.mono ?_))
  intro t ht
  exact ⟨((F.affine_slice A B.a t).mp ht.1).1,ht.2⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
