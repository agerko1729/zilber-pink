import ZilberPink.SliceWitnessRegion
import ZilberPink.SliceWitnessRank

/-!
# Sampling in both regular loci while avoiding the excluded offsets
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

variable (N : MaximalSystem I u t) (H : MaximalSystem I u (fun k => t k ∘ R n d))

def regularPiece (F : M.CoverProjection (d+1)) (q : Pol d) (k : ℕ)
    (Q : Finset (JetRing ((n+1)+(n+1)))) : Set (Vec ((n+1)+d)) :=
  {v ∈ (N.chart k).regularOpen 1 | v ∘ L n d ∈ Locus.positive Q ∧ eval (v ∘ L n d) F.pole ≠ 0 ∧
    eval (v ∘ R n d) q ≠ 0 ∧ eval (v ∘ R n d) (jac (H.p k)).det ≠ 0}

include D in
theorem reachable (hu : Tendsto u (I : Filter ℕ) atTop) {q : Pol d} (hq : Algebraic q)
    (hQ : LowHeightList I u Q)
    (hz : ∀ k, t k ∘ L n d ∈ range (F.position A) ∩ Locus.positive (Q k))
    (hr : ∀ᶠ k in (I : Filter ℕ), eval (t k ∘ R n d) q ≠ 0) :
    ∃ v : ℕ → Vec ((n+1)+d), Small I u v ∧
      ∀ᶠ k in (I : Filter ℕ), JoinedIn (regularPiece N H F q k (Q k)) (t k) (v k) := by
  classical
  let f := fun k => rename (L n d) F.pole * rename (R n d) (q * (jac (H.p k)).det)
  let S := fun k => insert (normTest (f k)) (projectTests (L n d) (Q k))
  have hp : LowHeight I u (fun _ => F.pole) := lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e))
  have hf : LowHeight I u f := (hp.rename (L n d)).mul
    (((lowHeight_const hu hq).mul ((H.low_jac hu).det hu) hu).rename (R n d)) hu
  obtain ⟨b,hb,hb'⟩ := hQ.exists_budget
  have hS : LowHeightList I u S := low_insert hu (low_normTest hu hf)
    (lowHeightList_of_tests hu hb (hb'.mono fun k h => projectTests_cost (L n d) h))
  have he (k) (v : Vec ((n+1)+d)) : v ∈ Locus.positive (S k) ↔ v ∘ L n d ∈ Locus.positive (Q k) ∧
      eval (v ∘ L n d) F.pole ≠ 0 ∧ eval (v ∘ R n d) q ≠ 0 ∧ eval (v ∘ R n d) (jac (H.p k)).det ≠ 0 := by
    rw [← positive_projectTests]
    simp only [S,Locus.positive,mem_setOf_eq,Finset.forall_mem_insert,normTest_eval,sq_pos_iff,norm_ne_zero_iff,
      f,map_mul,eval_rename,mul_ne_zero_iff]
    exact and_comm
  have ht : ∀ᶠ k in (I : Filter ℕ), t k ∈ Locus.positive (S k) := by
    filter_upwards [hr] with k hr
    refine (he ..).mpr ⟨(hz k).2,((D.equations _).mp (hz k).1).1,hr,?_⟩
    rw [RingHom.map_det]
    exact H.det k
  obtain ⟨v,hv,hpath⟩ := N.exists_reachable_sample hu hS ht
  refine ⟨v,hv,hpath.mono fun k h => h.mono fun w hw => ⟨⟨hw.2,?_⟩,(he ..).mp hw.1.1⟩⟩
  rw [mul_one,RingHom.map_det]
  exact hw.1.2.1

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
