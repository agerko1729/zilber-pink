import ZilberPink.SliceWitnessSample
import ZilberPink.PrescribedSlice

/-!
# Uniform polynomial cost of a replacement slice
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

variable [IrreducibleSpace X]

include D in
theorem uniform_replacement {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
      ∀ T : Finset (JetRing (n+1)), (∀ f ∈ T, f ∈ tests (Fin (n+1)) b) →
      ∀ a : A.offsets, F.plate A a ⊆ zeros T → ∀ z ∈ F.plate A a ∩ Locus.positive Q,
      ∀ B, CutsOut F A T B z → ∃ s : ℕ, (s:ℝ) ≤ (k:ℝ)^τ ∧ Replacement F A Q B z s := by
  by_contra! h
  let e := fun a : ℕ => (1:ℝ)/(a+1)
  have he (a) : 0 < e a := by unfold e; positivity
  choose k hk b hb Q hQ T hT t ht z hz B hB hf using fun a => h (e a) (a+1) (he a) (Nat.succ_pos a)
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto k (I : Filter ℕ) atTop := tendsto_atTop.mpr fun t =>
    ((eventually_ge_atTop t).filter_mono hi).mono fun a ha => ha.trans ((Nat.le_succ a).trans (hk a))
  have he' (δ : ℝ) (hd : 0 < δ) : ∀ᶠ a in (I : Filter ℕ), e a ≤ δ := by
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact (ht.mono_left hi).eventually (eventually_le_nhds hd)
  have hh : Subpower I b k := by
    apply (subpower_iff_rpow hu).mpr
    intro δ hd
    filter_upwards [he' δ hd,hu.eventually (eventually_ge_atTop 1)] with a ha hk
    exact (hb a).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) ha)
  obtain ⟨s,hs,hr⟩ := exists_replacement D t hu
    (lowHeightList_of_tests hu hh (.of_forall hQ)) (lowHeightList_of_tests hu hh (.of_forall hT)) hz ht hB
  obtain ⟨a,hr,hb⟩ := (hr.and ((subpower_iff_rpow hu).mp hs τ hτ)).exists
  exact hf a (s a) hb hr

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
