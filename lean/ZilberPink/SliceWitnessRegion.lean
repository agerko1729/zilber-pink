import ZilberPink.ParallelPlate
import ZilberPink.ParallelTail

/-!
# Equations on the joint locus of a point and its parallel offset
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

def zeros (T : Finset (JetRing (n+1))) : Set (Vec (n+1)) := {x | ∀ p ∈ T, eval x p = 0}

def region (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)
    (Q : Finset (JetRing ((n+1)+(n+1)))) (T : Finset (JetRing (n+1))) :=
  (range (F.position A) ∩ Locus.positive Q) ∩ zeros T

theorem plate_subset (a : A.offsets) (Q : Finset (JetRing ((n+1)+(n+1)))) {T : Finset (JetRing (n+1))}
    (ht : F.plate A a ⊆ zeros T) : F.plate A a ∩ Locus.positive Q ⊆ region F A Q T :=
  fun _ h => ⟨⟨h.1.1,h.2⟩,ht h.1⟩

abbrev L (n d : ℕ) : Fin (n+1) ↪ Fin ((n+1)+d) := Fin.castAddEmb d
abbrev R (n d : ℕ) : Fin d ↪ Fin ((n+1)+d) := Fin.natAddEmb (n+1)

variable (N : MaximalSystem I u t) (hu : Tendsto u (I : Filter ℕ) atTop)

include D hu in
theorem prime_graph (hz : ∀ k, (t k ∘ L n d) ∈ range (F.position A) ∧ F.offsetMap A (t k ∘ L n d) = t k ∘ R n d) :
    ∀ᶠ k in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime k), eval (v ∘ L n d) F.pole ≠ 0 →
      (v ∘ L n d) ∈ range (F.position A) ∧ F.offsetMap A (v ∘ L n d) = v ∘ R n d := by
  obtain ⟨H⟩ := exists_maximalSystem hu (fun k => t k ∘ L n d)
  have he (i) : ∀ᶠ k in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime k),
      F.offsetMap A (v ∘ L n d) i = v (R n d i) := by
    obtain ⟨q,hq,h⟩ := D.offset_polynomial hu i
    have hh := (N.low_iff hu ((hq.rename (L n d)).sub (lowHeight_X hu (R n d i)) hu)).mpr (.of_forall fun k => by
      simp only [map_sub,eval_rename,eval_X,← h,sub_eq_zero]
      exact congrFun (hz k).2 i)
    filter_upwards [hh] with k hh v hv
    simpa only [map_sub,eval_rename,eval_X,← h,sub_eq_zero] using hv _ hh
  filter_upwards [D.prime_position H hu (.of_forall fun k => (hz k).1),
    H.exact_projection_mem N (L n d) hu (.of_forall fun _ => rfl),eventually_all.mpr he] with k hp hh he v hv hn
  exact ⟨hp _ (fun p h => (eval_rename _ v p).symm.trans (hv _ (hh p h))) hn,funext fun i => he i v hv⟩

include hu in
theorem prime_zeros (hT : LowHeightList I u T) (hz : ∀ k, (t k ∘ L n d) ∈ zeros (T k)) :
    ∀ᶠ k in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime k), (v ∘ L n d) ∈ zeros (T k) := by
  have he : ∀ᶠ k in (I : Filter ℕ), ∀ p ∈ T k, rename (L n d) p ∈ (N.prime k).asIdeal := by
    apply hT.eventually_all
    intro q hq hm
    apply (N.low_iff hu (hq.rename (L n d))).mpr
    refine .of_forall fun k => ?_
    rw [eval_rename]
    rcases hm k with h | h
    · exact hz k _ h
    rw [h,map_zero]
  exact he.mono fun k he v hv p hp => (eval_rename _ v p).symm.trans (hv _ (he p hp))

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
