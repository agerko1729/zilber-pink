import ZilberPink.OpenProjectionLift
import ZilberPink.QuotientMoments
import ZilberPink.OrbitSymmetric

/-!
# Holomorphic pullback and finite stabilizers

Finitely many symmetric moments of normalized frames suffice
to test analytic pullback at all nearby parameters. The lifts
only need to be continuous at the point being tested.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Set Filter ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) {A : Set (PolarizedQuotient w a Q Γ)}
    {g : Vec k → PolarizedQuotient w a Q Γ} {t : Vec k}

include hQ in
private theorem analytic_pullback_cluster (R : Representatives C Γ) [Fintype (flagStabilizer Γ C)]
    (l : Mat r ≃L[ℂ] Vec d) (F : Vec k → polarizedFrames w a Q) (hc : ContinuousAt F t)
    (hF : ∀ u, mk Γ (F u) = g u) (hR : F t ∈ R.region) (hA : ∀ᶠ u in 𝓝 t, g u ∈ A)
    (hm : OrbitSymmetric.BoundedMoments (fun e u => l (R.lift e (F u).val)) t)
    {v : PolarizedQuotient w a Q Γ → ℂ} (hv : FrameHolomorphic A (g t) v) :
    AnalyticAt ℂ (v ∘ g) t := by
  let X := fun e u => l (R.lift e (F u).val)
  have hfc : ContinuousAt (fun u => (F u).val) t :=
    (continuous_subtype_val.tendsto (F t)).comp hc
  have ha (e) : ContinuousAt (X e) t :=
    (l.continuous.tendsto _).comp ((R.analytic e _ hR).continuousAt.tendsto.comp hfc)
  obtain ⟨T, he, hT⟩ := R.same 1 (F t) hR
  have h₀ : l.symm (X 1 t) = T.val := (l.symm_apply_apply _).trans he.symm
  rw [← hF t, ← hT] at hv
  obtain ⟨f, hf, heq⟩ := (frameHolomorphic_iff hQ T).mp hv
  rw [nhds_subtype] at heq
  obtain ⟨U, hU, hu⟩ := mem_comap.mp heq
  apply analyticAt_of_orbitCluster ha hm 1 (hf.comp_of_eq (l.symm.analyticAt _) h₀)
  intro e he
  have hlim : Tendsto (l.symm ∘ X e) (𝓝 t) (𝓝 T.val) := by
    rw [← h₀, ← he]
    exact (l.symm.continuous.continuousAt.comp (ha e)).tendsto
  filter_upwards [hc (R.isOpen.mem_nhds hR), hlim.eventually hU, hA] with u hr hu' hm
  obtain ⟨B, hb, hB⟩ := R.same e (F u) hr
  have he : l.symm (X e u) = B.val := (l.symm_apply_apply _).trans hb.symm
  have hq := hB.trans (hF u)
  change l.symm (X e u) ∈ U at hu'
  change f (l.symm (X e u)) = v (g u)
  rw [he, ← hq]
  exact hu (a := B) (show B.val ∈ U from he ▸ hu') (hq.symm ▸ hm)

include hQ hI in
/-- The neighborhood works simultaneously for all scalar germs
at the nearby centers. -/
theorem eventually_analytic_pullback
    (hg : ∀ᶠ u in 𝓝 t, ContinuousAt g u) (hm : ∀ᶠ u in 𝓝 t, g u ∈ A)
    (ha : ∀ v : PolarizedQuotient w a Q Γ → ℂ,
      FrameHolomorphic univ (g t) v → AnalyticAt ℂ (v ∘ g) t) :
    ∀ᶠ u in 𝓝 t, ∀ v : PolarizedQuotient w a Q Γ → ℂ,
      FrameHolomorphic A (g u) v → AnalyticAt ℂ (v ∘ g) u := by
  classical
  letI := t2Space (w := w) (a := a) Γ hQ hI
  have hp := isOpenQuotientMap (w := w) (a := a) Γ hQ
  obtain ⟨C, hc⟩ := hp.surjective (g t)
  let K := flagStabilizer Γ C
  haveI : Finite K := finite_flagStabilizer hQ hI C
  letI := Fintype.ofFinite K
  obtain ⟨R⟩ := exists_representatives C hQ hI
  let l := (Module.finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  let n := Module.finrank ℂ (Mat r)
  let J := Fin n → Fin (Fintype.card K + 1)
  let P := fun (b : J) B => ∏ j, l B j ^ (b j).val
  have hP (b) : AnalyticAt ℂ (P b) C.val :=
    Finset.analyticAt_fun_prod _ fun j _ => (analyticAt_pi_iff.mp (l.analyticAt C.val) j).pow _
  choose v hv he using fun b => R.analytic_sum (hP b)
  have hh (b) := (ha (v b) (hc ▸ hv b)).eventually_analyticAt
  have hO : mk Γ '' R.region ∈ 𝓝 (g t) := by
    rw [← hc]
    exact hp.isOpenMap.image_mem_nhds (R.isOpen.mem_nhds R.mem)
  filter_upwards [hg, eventually_eventually_nhds.mpr hm, hg.self_of_nhds hO, eventually_all.mpr hh]
    with u hu hm hR hh f hf
  obtain ⟨B, hB, hb⟩ := hR
  obtain ⟨s, hs, hs', heq⟩ := exists_continuousAt_lift hp B
  rw [hb] at hs hs'
  let F := s ∘ g
  have hF : ContinuousAt F u := hs'.comp hu
  have h₁ : F u ∈ R.region := by rwa [show F u = B from hs]
  have h₂ (x) : mk Γ (F x) = g x := heq (g x)
  apply analytic_pullback_cluster hQ R l F hF h₂ h₁ hm ?_ hf
  intro b
  apply (hh b).congr
  filter_upwards [hF (R.isOpen.mem_nhds h₁)] with x hx
  exact (congrArg (v b) (h₂ x).symm).trans (he b (F x) hx)

end ZilberPink.Coordinates.PolarizedQuotient
