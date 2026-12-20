import ZilberPink.BBTLegendrePeriod
import ZilberPink.ACPFiber
import ZilberPink.ChosenPeriodZero
import ZilberPink.PeriodDomain
import ZilberPink.LowRank

/-!
# The modular invariant of an integral half-plane system

It is single valued, analytic in affine coordinates, and has
Zariski-closed fibers even when the base is noncompact.
-/

namespace ZilberPink.Coordinates.UpperCharts

open Set Filter Legendre
open Legendre.Modular (level frameJ polarizedJ)
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (U : UpperCharts M)

def jValue (x : X) : ℂ := Delta.J (U.value x x) + 768

theorem jValue_patch {x i : X} (hi : x ∈ U.patch i) : U.jValue x = Delta.J (U.value i x) + 768 := by
  let V := U.variation
  let B : Flags := ⟨V.H x x,(V.polarized x x (V.covers x)).mem_polarizedFrames⟩
  let C : Flags := ⟨V.H i x,(V.polarized i x hi).mem_polarizedFrames⟩
  have he : PolarizedQuotient.mk level B = PolarizedQuotient.mk level C :=
    (PolarizedQuotient.mk_eq_iff ..).mpr ⟨V.transition hi (V.covers x),
      ⟨V.transition_integral hi (V.covers x),V.isometry i x x hi (V.covers x)⟩,
      fun p => (V.transition_step hi (V.covers x) p).symm⟩
  have h := (Modular.mk_eq_iff_frameJ B C).mp he
  change frameJ (splitting (U.value x x)) = frameJ (splitting (U.value i x)) at h
  simpa only [jValue,frameJ,splitting,slope_frame] using h

variable [IrreducibleSpace X]

theorem analytic_jValue (hs : M.Smooth) (x : X) : M.GermAnalytic U.jValue x := by
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  have hi : L.g 0 ∈ U.patch x := by rw [L.center]; exact U.covers x
  have ha := (Delta.modular_J.analytic _ (U.pos x _ hi)).comp_of_eq (U.analytic x _ L.g L.plot hi) rfl
  apply ProjectiveModel.GermAnalytic.of_plot L
  have h : AnalyticAt ℂ (fun t => Delta.J (U.value x (L.g t)) + 768) 0 := ha.add analyticAt_const
  apply h.congr
  exact (L.plot.eventually_of_near (U.openPatch x _ hi)).mono fun _ ht => (U.jValue_patch ht).symm

theorem period_jValue (hs : M.Smooth) (z x : X) :
    polarizedJ (U.variation.hodgePeriodMap (U.monodromy_le_level z) hs (M.point x)).val =
      U.jValue x := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let V := U.variation
  have he : V.transportChange γ ∈ level := ⟨V.transportChange_integral γ,V.transportChange_isometry γ⟩
  change frameJ ((V.transportChange γ).l * V.H x x) = _
  rw [Modular.frameJ_mul he (V.polarized x x (V.covers x)).mem_polarizedFrames]
  change frameJ (splitting (U.value x x)) = _
  rw [frameJ,splitting,slope_frame,jValue]

theorem isClosed_jValue_fiber (hs : M.Smooth) (c : ℂ) : IsClosed (U.jValue ⁻¹' {c}) := by
  by_cases hc : c ∈ range U.jValue
  swap
  · rw [show U.jValue ⁻¹' {c} = ∅ from subset_empty_iff.mp fun y hy => (hc ⟨y,hy⟩).elim]
    exact isClosed_empty
  obtain ⟨z,rfl⟩ := hc
  let V := U.variation
  let hΓ := U.monodromy_le_level z
  have he : U.jValue ⁻¹' {U.jValue z} = V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ z} := by
    ext y
    change U.jValue y = U.jValue z ↔ V.chosenPeriodMap hΓ y = V.chosenPeriodMap hΓ z
    rw [← U.period_jValue hs z y,← U.period_jValue hs z z,← V.hodgePeriodMap_eq_iff hs hΓ y z]
    exact ⟨fun h => Subtype.ext (Modular.injective_polarizedJ h),fun h => congrArg (fun b => polarizedJ b.val) h⟩
  rw [he]
  have hd := V.domain_le_one_low_rank (by decide) (whole X)
  have hp := V.period_le_domain (whole X)
  by_cases ha : V.data.a (whole X) = 1
  · exact V.isClosed_domain_fiber_one hs hΓ (U.arithmetic_level hs ha z).domain (hp.trans hd) _
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  have hh : V.data.p (whole X) = 0 := by omega
  rw [show V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ z} = univ from
    eq_univ_of_forall fun x => V.chosenPeriodMap_eq_of_period_zero hΓ hs hh x z]
  exact isClosed_univ

end
end ZilberPink.Coordinates.UpperCharts
