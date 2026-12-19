import ZilberPink.BBTSquareInvariant

/-!
# The two-dimensional quotient over the affine j-plane
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates DomainQuotient Set Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

def jPair (v : Vec 2) : Vec 2 := fun i => jInvariant (v i)

theorem exists_jPair (w : Vec 2) : ∃ v, (∀ i, v i ≠ 0 ∧ v i ≠ 1) ∧ jPair v = w := by
  choose x hx hy he using fun i => exists_jInvariant (w i)
  exact ⟨x,fun i => ⟨hx i,hy i⟩,funext he⟩

theorem map_nhds_jPair {v : Vec 2} (hv : ∀ i, v i ≠ 0 ∧ v i ≠ 1) :
    map jPair (𝓝 v) = 𝓝 (jPair v) := by
  change map (Pi.map fun _ : Fin 2 => jInvariant) _ = _
  rw [nhds_pi,nhds_pi,map_piMap_pi_finite]
  exact congrArg Filter.pi (funext fun i => map_nhds_jInvariant (hv i).1 (hv i).2)

theorem analyticAt_jPair {v : Vec 2} (hv : ∀ i, v i ≠ 0 ∧ v i ≠ 1) : AnalyticAt ℂ jPair v := by
  apply AnalyticAt.pi
  intro i
  have ha : AnalyticAt ℂ jInvariant (v i) := by
    have hn : (v i)^2*(1-v i)^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hv i).1) (pow_ne_zero _ (sub_ne_zero.mpr (hv i).2.symm))
    unfold jInvariant
    fun_prop
  exact ha.comp_of_eq (analyticAt_pi_iff.mp analyticAt_id i) rfl

variable {D : Set Flags} (hD : FullDomain D) (i : Fin 2 → Patch)

def jLift (v : Vec 2) : D := by
  classical
  let w : upper := if h : ∀ k, v k ∈ (i k).region then
    ⟨fun k => (i k).value (v k),fun k => (i k).positive_value (h k)⟩
    else ⟨fun _ => Complex.I,fun _ => by simp⟩
  exact ⟨flag w,hD.contains w⟩

variable {v : Vec 2}

theorem near_region (hv : ∀ k, v k ∈ (i k).region) : ∀ᶠ u in 𝓝 v, ∀ k, u k ∈ (i k).region :=
  eventually_all.mpr fun k => ((continuous_apply k).tendsto v).eventually ((i k).isOpen.eventually_mem (hv k))

theorem jLift_eq (hv : ∀ k, v k ∈ (i k).region) :
    (jLift hD i v).val.val = frame (fun k => (i k).value (v k)) := by simp [jLift,hv,flag]

theorem jLift_analytic (hv : ∀ k, v k ∈ (i k).region) :
    AnalyticAt ℂ (fun t => (jLift hD i t).val.val) v := by
  have ha : AnalyticAt ℂ (fun u : Vec 2 => fun k => (i k).value (u k)) v :=
    AnalyticAt.pi fun k => ((i k).analytic_value (hv k)).comp_of_eq (analyticAt_pi_iff.mp analyticAt_id k) rfl
  exact ((analytic_frame _).comp ha).congr ((near_region i hv).mono fun _ h => (jLift_eq hD i h).symm)

theorem jLift_continuous (hv : ∀ k, v k ∈ (i k).region) : ContinuousAt (jLift hD i) v :=
  tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (jLift_analytic hD i hv).continuousAt)

theorem invariant_jLift (hv : ∀ k, v k ∈ (i k).region) :
    invariant (DomainQuotient.project (jLift hD i v)) = jPair v := by
  have hd : Displays (jLift hD i v).val.val (fun k => (i k).value (v k)) :=
    ⟨fun k => (i k).positive_value (hv k),fun _ => by rw [jLift_eq hD i hv]⟩
  rw [invariant_project hD]
  exact funext fun k => (hd.frameJ_eq k).trans (Delta.J_patch _ (hv k))

include hD in
theorem surjective_invariant : Surjective (invariant (D := D)) := by
  intro w
  obtain ⟨v,hv,rfl⟩ := exists_jPair w
  exact ⟨_,invariant_jLift hD (Patch.pick ∘ v) (fun k => Patch.covers (hv k).1 (hv k).2)⟩

def invariantEquiv : DomainQuotient level D ≃ Vec 2 :=
  Equiv.ofBijective invariant ⟨injective_invariant hD,surjective_invariant hD⟩

theorem inverse_jPair (hv : ∀ k, v k ∈ (i k).region) :
    (invariantEquiv hD).symm (jPair v) = DomainQuotient.project (jLift hD i v) :=
  (invariantEquiv hD).symm_apply_eq.mpr (invariant_jLift hD i hv).symm

theorem continuous_inverse : Continuous (invariantEquiv hD).symm := by
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨v,hv,rfl⟩ := exists_jPair w
  let i := Patch.pick ∘ v
  have hi : ∀ k, v k ∈ (i k).region := fun k => Patch.covers (hv k).1 (hv k).2
  have hc := (isOpenQuotientMap isometry hD.saturated).continuous
  have hh : ContinuousAt ((invariantEquiv hD).symm ∘ jPair) v :=
    (hc.continuousAt.comp (jLift_continuous hD i hi)).congr_of_eventuallyEq
      ((near_region i hi).mono fun _ h => inverse_jPair hD i h)
  change map _ (𝓝 (jPair v)) ≤ _
  rw [← map_nhds_jPair hv,map_map]
  exact hh.tendsto

def jPlane : DomainQuotient level D ≃ₜ Vec 2 where
  toEquiv := invariantEquiv hD
  continuous_toFun := continuous_invariant hD
  continuous_invFun := continuous_inverse hD

end
end ZilberPink.Legendre.ModularSquare
