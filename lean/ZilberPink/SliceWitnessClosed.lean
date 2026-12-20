import ZilberPink.SliceWitnessBranch
import ZilberPink.SliceWitnessPersist
import ZilberPink.ParallelPaths

/-!
# Prescribing a closed subset of the projective base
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

variable (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p) {Y : Set X}

def liftTests (T : Finset (Pol n)) : Finset (Pol (n+1)) := T.image (MvPolynomial.rename Fin.succ)

theorem liftTests_iff (T : Finset (Pol n)) (v : Vec (n+1)) :
    v ∈ zeros (liftTests T) ↔ ∀ p ∈ T, eval (Fin.tail v) p = 0 := by
  simp only [zeros,mem_setOf_eq,liftTests,Finset.forall_mem_image,eval_rename]
  rfl

theorem closed_tests (hY : IsClosed Y) :
    ∃ B : Finset (Pol (n+1)), ∀ v ∈ range (F.position A), v ∈ zeros B ↔ M.value (F.ambient A v) ∈ Y := by
  obtain ⟨K,hK,rfl⟩ := (M.closed_iff Y).mp hY
  obtain ⟨E,hE⟩ := hK.1
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (IsNoetherian.noetherian (Ideal.span E))
  refine ⟨liftTests T,fun v hv => ?_⟩
  obtain ⟨h,hv⟩ := F.ambient_mem A v hv
  rw [liftTests_iff,mem_preimage,M.cone_chart h hK,hv,hE]
  refine ⟨fun ht => ?_,fun h p hp => h p (hT hp)⟩
  have hh : E ⊆ RingHom.ker (MvPolynomial.eval (Fin.tail v)) := by
    rw [← Submodule.span_le,he,Submodule.span_le]
    exact ht
  exact hh

theorem cutsOut_of_near (T : Finset (Pol n)) {B : Finset (Pol (n+1))}
    (hB : ∀ v ∈ range (F.position A), v ∈ zeros B ↔ M.value (F.ambient A v) ∈ Y)
    {v : Vec (n+1)} (hv : v ∈ range (F.position A))
    (hh : M.Near (M.value (F.ambient A v)) (fun x => (∀ p ∈ T, eval (M.chart F.j x) p = 0) → x ∈ Y)) :
    CutsOut F A (liftTests T) B v := by
  have ht : ∀ᶠ y in 𝓝 (F.ambient A v), (∀ p ∈ T, eval (M.chart F.j (M.value y)) p = 0) → M.value y ∈ Y :=
    (M.eventually_point_iff _ _).mpr hh
  filter_upwards [eventually_nhdsWithin_iff.mp ((F.ambient_continuous A v hv).eventually ht)] with w h hw hz
  apply (hB w hw).mpr
  apply h hw
  rw [(F.ambient_mem A w hw).2]
  exact (liftTests_iff T w).mp hz

theorem plate_of_local_equations [IrreducibleSpace X] (T : Finset (Pol n)) (a : A.offsets) {v : Vec (n+1)}
    (hv : v ∈ F.plate A a)
    (hz : ∃ᶠ y in 𝓝 v, y ∈ F.plate A a ∧ y ≠ v ∧ ∀ p ∈ T, eval (Fin.tail y) p = 0) :
    F.plate A a ⊆ zeros (liftTests T) := by
  let G := (F.curve (A.line a)).planeModel
  have he : G.F.affine = F.plate A a := F.affine_eq_plate A a
  rw [← he] at hv hz ⊢
  intro z h p hp
  have hh := hz.mono fun y hy => (liftTests_iff T y).mpr hy.2.2 p hp
  have hc : eval v p = 0 := (isClosed_eq (continuous_eval p) continuous_const).closure_subset
    (mem_closure_iff_frequently.mpr hh)
  exact G.polynomial_zero_of_accumulation p hv hc
    (hz.mono fun y hy => ⟨hy.1,hy.2.1,(liftTests_iff T y).mpr hy.2.2 p hp⟩) z h

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
