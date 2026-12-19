import ZilberPink.BBTLegendreClasses
import ZilberPink.DomainRegular

/-!
# The period classes over the j-line
-/

namespace ZilberPink.Legendre.Modular

open Coordinates UpperCharts DomainQuotient Filter Set Function
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {D : Set Flags}

def invariant (y : DomainQuotient level D) : ℂ := polarizedJ y.val

@[simp] theorem invariant_project (B : D) :
    invariant (DomainQuotient.project B) = frameJ B.val.val := rfl

theorem continuous_invariant : Continuous (invariant (D := D)) :=
  continuous_polarizedJ.comp continuous_subtype_val

theorem injective_invariant : Injective (invariant (D := D)) :=
  fun _ _ he => Subtype.ext (injective_polarizedJ he)

theorem holomorphic_invariant (y : DomainQuotient level D) : Holomorphic univ y invariant := by
  obtain ⟨C,rfl⟩ := surjective_project y
  exact ⟨C,rfl,frameJ,analytic_frameJ C.val.property,Eventually.of_forall fun _ _ => rfl⟩

variable (hD : D = univ)

include hD in
theorem locallySaturated : LocallySaturated level D := by
  rw [hD]
  exact fun _ _ => Eventually.of_forall fun _ _ => mem_univ _

/-- A holomorphic choice of filtration frame on the patch. -/
def jLift (i : Patch) (x : ℂ) : D := by
  classical
  let B : Flags := if h : x ∈ i.region then ⟨frame (i.value x) 0,frame_flag (i.positive_value h)⟩
    else ⟨frame Complex.I 0,frame_flag (by simp)⟩
  exact ⟨B,hD ▸ mem_univ _⟩

theorem jLift_eq (i : Patch) {x : ℂ} (hx : x ∈ i.region) :
    (jLift hD i x).val.val = frame (i.value x) 0 := by simp [jLift,hx]

theorem jLift_analytic (i : Patch) {x : ℂ} (hx : x ∈ i.region) :
    AnalyticAt ℂ (fun t => (jLift hD i t).val.val) x :=
  ((analytic_flag _).comp (i.analytic_value hx)).congr
    ((i.isOpen.eventually_mem hx).mono fun _ h => (jLift_eq hD i h).symm)

theorem jLift_continuous (i : Patch) {x : ℂ} (hx : x ∈ i.region) : ContinuousAt (jLift hD i) x :=
  tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (jLift_analytic hD i hx).continuousAt)

theorem invariant_jLift (i : Patch) {x : ℂ} (hx : x ∈ i.region) :
    invariant (DomainQuotient.project (jLift hD i x)) = jInvariant x := by
  rw [invariant_project,jLift_eq hD i hx,frameJ,slope_frame,Delta.J_patch i hx]

include hD in
theorem surjective_invariant : Surjective (invariant (D := D)) := by
  intro w
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant w
  exact ⟨_,invariant_jLift hD _ (Patch.covers hx hx')⟩

def invariantEquiv : DomainQuotient level D ≃ ℂ :=
  Equiv.ofBijective invariant ⟨injective_invariant,surjective_invariant hD⟩

theorem inverse_jInvariant (i : Patch) {x : ℂ} (hx : x ∈ i.region) :
    (invariantEquiv hD).symm (jInvariant x) = DomainQuotient.project (jLift hD i x) :=
  (invariantEquiv hD).symm_apply_eq.mpr (invariant_jLift hD i hx).symm

theorem continuous_inverse : Continuous (invariantEquiv hD).symm := by
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant w
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx hx'
  have hc := (isOpenQuotientMap (Γ := level) (fun _ h => h.2) (locallySaturated hD)).continuous
  have hh : ContinuousAt ((invariantEquiv hD).symm ∘ jInvariant) x :=
    (hc.continuousAt.comp (jLift_continuous hD i hi)).congr_of_eventuallyEq
      ((i.isOpen.eventually_mem hi).mono fun _ h => inverse_jInvariant hD i h)
  change map _ (𝓝 (jInvariant x)) ≤ _
  rw [← map_nhds_jInvariant hx hx',map_map]
  exact hh.tendsto

def jLine : DomainQuotient level D ≃ₜ ℂ where
  toEquiv := invariantEquiv hD
  continuous_toFun := continuous_invariant
  continuous_invFun := continuous_inverse hD

end
end ZilberPink.Legendre.Modular
