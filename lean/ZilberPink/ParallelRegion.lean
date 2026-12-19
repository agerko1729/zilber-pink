import ZilberPink.ParallelPackets
import ZilberPink.ParallelSelection
import ZilberPink.ParallelCenters

/-!
# Full arithmetic fiber translations in a prescribed low region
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

theorem region_packets (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hz : ∀ᶠ a in (I : Filter ℕ), z a ∈ range (F.position A) ∩ Locus.positive (Q a)) :
    ∃ (B : ℕ → D.Mark), Subpower I (fun a => finrank ℚ (B a).J) u ∧ Small I u (fun a => (B a).center) ∧
      (∀ᶠ a in (I : Filter ℕ), JoinedIn (range (F.position A) ∩ Locus.positive (Q a)) (z a) (B a).center) ∧
      ∃ (y : ℕ → Vec (n+1)) (N : MaximalSystem I u y) (r : ℕ → ℕ),
        (∀ i, Moderate I u 0 (fun k => y k i)) ∧ Gap I u 0 y ∧ dimension N.s = 1 ∧ Subpower I r u ∧
        ∃ j : Fin (dimension N.s) ↪ Fin (n+1), IndependentResidue I u 0 (fun a => y a ∘ j) ∧
          ∀ κ > (0:ℝ), ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
            Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
            (∀ T : N.FineSheet a j (fineRadius u κ a), MapsTo T.lift (ball (y a ∘ j) (fineRadius u κ a))
              (Accessible F A (B a).a (B a).center (Q a) (r a))) ∧
            Packets hF (B a) N a j κ ε η δ := by
  obtain ⟨B,hdeg,hsmall,hb⟩ := D.exists_marks hu hQ hz
  have ht : Small I u (fun a => (B a).a.val) := by
    rw [← show (fun a => F.offsetMap A (B a).center) = (fun a => (B a).a.val) from funext fun a => (B a).center_offset]
    exact (D.offset_polynomial hu).small hu hsmall
  have hbase : ∀ᶠ a in (I : Filter ℕ), (B a).center ∈ F.plate A (B a).a ∩ Locus.positive (Q a) :=
    hb.mono fun a h => ⟨⟨h.target_mem.1,(B a).center_offset⟩,h.target_mem.2⟩
  obtain ⟨y,N,r,hm,hg,hd,hr,hy,hh⟩ := D.exists_centers hu hQ ht hbase
  obtain ⟨j,hj,h⟩ := moving_packets hF B N hu hdeg ht hd hy hm hg
  refine ⟨B,hdeg,hsmall,hb,y,N,r,hm,hg,hd,hr,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,η,δ,he,hη,hδ,h⟩ := h κ hk
  refine ⟨ε,η,δ,he,hη,hδ,?_⟩
  filter_upwards [h,hh κ hk] with a h hr
  exact ⟨h.1,hr j,h.2⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
