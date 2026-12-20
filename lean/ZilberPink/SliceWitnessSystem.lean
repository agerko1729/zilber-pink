import ZilberPink.SliceWitnessRegion
import ZilberPink.SliceWitnessTangent
import ZilberPink.SliceWitnessGeneric

/-!
# Projection onto the offsets drops dimension on the arithmetic locus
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
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}
namespace Constrained

variable {t : ℕ → Vec ((n+1)+d)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {T : ℕ → Finset (JetRing (n+1))}

variable [IrreducibleSpace X] (a : ℕ → A.offsets) {z : ℕ → Vec (n+1)}

theorem exists_system (hu : Tendsto u (I : Filter ℕ) atTop)
    {U : ℕ → Set (Vec (n+1))} (hU : ∀ k, IsOpen (U k))
    (hz : ∀ k, z k ∈ F.plate A (a k) ∩ U k) :
    ∃ (w : ℕ → Vec ((n+1)+d)) (N : MaximalSystem I u w) (H : MaximalSystem I u (fun k => w k ∘ R n d)),
      (∀ k, JoinedIn (F.plate A (a k) ∩ U k) (z k) (w k ∘ L n d)) ∧
      (∀ k, w k ∘ R n d = (a k).val) ∧ dimension H.s < dimension N.s := by
  classical
  let G := fun k => (F.curve (A.line (a k))).planeModel
  have hs (k) : z k ∈ (G k).F.affine ∩ U k := by
    rw [show (G k).F.affine = _ from F.affine_eq_plate A (a k)]
    exact hz k
  choose b g hp hg hv ht using fun k =>
    (G k).joined_branch (hU k) (hs k) (a k).val (tests_finite (Fin ((n+1)+d)) (u k)).toFinset
  let f := fun k t => Fin.append (g k t) (a k).val
  let w := fun k => f k (b k)
  obtain ⟨N⟩ := exists_maximalSystem hu w
  obtain ⟨H⟩ := exists_maximalSystem hu (fun k => w k ∘ R n d)
  have hl (k t) : f k t ∘ L n d = g k t := funext fun i => Fin.append_left ..
  have hr (k t) : f k t ∘ R n d = (a k).val := funext fun i => Fin.append_right ..
  refine ⟨w,N,H,?_,fun k => hr k _,N.projection_drop (R n d) H hu ?_⟩
  · intro k
    rw [← F.affine_eq_plate A (a k),show w k ∘ L n d = _ from hl k _]
    exact hp k
  apply N.vertical_of_tests (R n d) (g:=f) (k:=L n d 0) hg (fun _ => rfl)
  · exact fun k => .of_forall fun t => (hr k t).trans (hr k _).symm
  · exact fun k => (hv k).mono fun t h => (congrFun (hl k t) 0).trans h
  exact fun k p h => ht k p ((tests_finite (Fin ((n+1)+d)) (u k)).mem_toFinset.mpr h)

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
