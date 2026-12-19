import ZilberPink.ParallelField
import ZilberPink.BandRegionFine

/-!
# Persistence of the fixed parallel equations on a low prime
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

theorem algebraic_of_mem {x : ℂ} (h : x ∈ D.E) : IsAlgebraic ℚ x :=
  (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨x,h⟩ : D.E)).algHom D.E.val

include D in
theorem offset_polynomial (hu : Tendsto u (I : Filter ℕ) atTop) : PolynomialMap I u (fun _ => F.offsetMap A) :=
  fun i => ⟨_,lowHeight_const hu (fun e => D.algebraic_of_mem (D.shift i.succ e)),fun _ _ => rfl⟩

include D in
theorem prime_position (N : MaximalSystem I u z) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : ∀ᶠ a in (I : Filter ℕ), z a ∈ range (F.position A)) :
    ∀ᶠ a in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime a), eval v F.pole ≠ 0 → v ∈ range (F.position A) := by
  have he : ∀ᶠ a in (I : Filter ℕ), ∀ p ∈ D.D, p ∈ (N.prime a).asIdeal := by
    apply (eventually_all_finset D.D).mpr
    intro p hp
    have hl := lowHeight_const hu (fun e => D.algebraic_of_mem (D.coeff p hp e))
    exact (N.low_iff hu hl).mpr (hz.mono fun _ h => ((D.equations _).mp h).2 p hp)
  exact he.mono fun a h v hv hn => (D.equations v).mpr ⟨hn,fun p hp => hv _ (h p hp)⟩

include D in
theorem prime_offset (N : MaximalSystem I u z) (hu : Tendsto u (I : Filter ℕ) atTop)
    {t : ℕ → Vec d} (ht : Small I u t) (hz : ∀ᶠ a in (I : Filter ℕ), F.offsetMap A (z a) = t a) :
    ∀ᶠ a in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime a), F.offsetMap A v = t a := by
  have he : ∀ᶠ a in (I : Filter ℕ), ∀ i : Fin d, F.shift A i.succ - C (t a i) ∈ (N.prime a).asIdeal := by
    apply eventually_all.mpr
    intro i
    have hl := lowHeight_const hu (fun e => D.algebraic_of_mem (D.shift i.succ e))
    apply (N.low_iff hu (hl.sub (ht.coeff i) hu)).mpr
    filter_upwards [hz] with a h
    rw [map_sub,eval_C,sub_eq_zero]
    exact congrFun h i
  filter_upwards [he] with a he v hv
  ext i
  have h := hv _ (he i)
  rwa [map_sub,eval_C,sub_eq_zero] at h

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
