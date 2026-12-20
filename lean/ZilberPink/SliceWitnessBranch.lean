import ZilberPink.SliceWitnessRegion
import ZilberPink.AAETangent

/-!
# Preserving a selected algebraic germ without a height bound on its equations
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

def CutsOut (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)
    (T B : Finset (JetRing (n+1))) (z : Vec (n+1)) : Prop :=
  ∀ᶠ y in 𝓝 z, y ∈ range (F.position A) → y ∈ zeros T → y ∈ zeros B

variable (N : MaximalSystem I u t) {B : ℕ → Finset (JetRing (n+1))}

include D in
theorem prime_branch (hu : Tendsto u (I : Filter ℕ) atTop)
    (hg : ∀ k, (t k ∘ L n d) ∈ range (F.position A) ∧ F.offsetMap A (t k ∘ L n d) = t k ∘ R n d)
    (hT : LowHeightList I u T) (hz : ∀ k, t k ∘ L n d ∈ zeros (T k))
    (he : ∀ k, CutsOut F A (T k) (B k) (t k ∘ L n d)) :
    ∀ᶠ k in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime k), (v ∘ L n d) ∈ zeros (B k) := by
  filter_upwards [prime_graph D N hu hg,prime_zeros N hu hT hz,N.system.zero] with k hgraph hzero hrow v hv p hp
  let C := N.chart k
  let f := selectMap (L n d)
  have ht : Tendsto (f ∘ C.c) (𝓝 0) (𝓝 (t k ∘ L n d)) :=
    (f.continuous.tendsto (t k)).comp (by simpa only [C.center] using C.analytic.continuousAt.tendsto)
  have hn := (continuous_eval F.pole).continuousAt.eventually_ne (((D.equations _).mp (hg k).1).1)
  have hh : rename (L n d) p ∈ (N.prime k).asIdeal := by
    change ∀ᶠ y in 𝓝 0, eval (C.c y) (rename (L n d) p) = 0
    filter_upwards [ht.eventually (he k),ht.eventually hn,C.eventually_locus hrow] with y hy hn hm
    rw [eval_rename]
    exact hy (hgraph _ hm hn).1 (hzero _ hm) p hp
  exact (eval_rename _ _ _).symm.trans (hv _ hh)

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
