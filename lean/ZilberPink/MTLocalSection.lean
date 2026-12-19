import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.MTGenericLift

/-!
# From a dense quotient to a local section and surjectivity

Translate the generic section to the identity. Its derivative
lifts Lie directions, and the section makes membership in the
image locally constant on the target group.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Filter Set MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} (P : MTQuotient r s) {G : Set (Mat r)} {H : Set (Mat s)}

theorem exists_local_lift (hG : RationalGroup G) (hp : (vanishing G).IsPrime)
    (hH : RationalGroup H) (hr : ∀ A ∈ G, P.Respects A)
    (hm : MapsTo P.l G H) (hd : H ⊆ affine (P.l '' G)) :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ P.l (L B) = B := by
  obtain ⟨A, hA, f, hf, hf₀, he⟩ := P.exists_generic_lift hG hp
  obtain ⟨B, hB, _, hBA⟩ := hG.inverse_mem A hA
  let g := fun T => P.l A * T
  let L := fun T => B * f (g T)
  have hg : AnalyticAt ℂ g 1 := (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ (P.l A))).analyticAt _
  have hg₀ : g 1 = P.l A := mul_one _
  have hL : AnalyticAt ℂ L 1 := ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B)).analyticAt _).comp
    (hf.comp_of_eq hg hg₀)
  refine ⟨L, hL, by simp only [L, hg₀, hf₀, hBA], ?_⟩
  have ht : Tendsto g (𝓝 1) (𝓝 (P.l A)) := by simpa only [hg₀] using hg.continuousAt.tendsto
  filter_upwards [ht.eventually he] with T h hT
  obtain ⟨hu, heq⟩ := h (hd (hH.mul_mem _ (hm hA) _ hT))
  refine ⟨hG.mul_mem _ hB _ hu, ?_⟩
  change P.l (B * f (g T)) = T
  rw [P.l_mul (hr _ hB), heq, show g T = P.l A * T from rfl,
    ← mul_assoc, ← P.l_mul (hr _ hB), hBA, P.l_one, one_mul]

theorem surjOn_of_local_lift (hG : RationalGroup G) (hH : RationalGroup H)
    (hc : IsPreconnected H) (hr : ∀ A ∈ G, P.Respects A)
    {L : Mat s → Mat r} (he : ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ P.l (L B) = B) :
    SurjOn P.l G H := by
  haveI : PreconnectedSpace H := Subtype.preconnectedSpace hc
  have hl : IsLocallyConstant (fun B : H => B.val ∈ P.l '' G) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun B => ?_
    obtain ⟨D, hD, hBD, hDB⟩ := hH.inverse_mem B.val B.property
    have ht : Tendsto (fun y : H => D * y.val) (𝓝 B) (𝓝 1) := by
      simpa only [hDB] using (show Continuous (fun y : H => D * y.val) by fun_prop).tendsto B
    filter_upwards [ht.eventually he] with y hy
    obtain ⟨hT, hproj⟩ := hy (hH.mul_mem _ hD _ y.property)
    let T := L (D * y.val)
    have hBT : B.val * P.l T = y.val := by rw [hproj, ← mul_assoc, hBD, one_mul]
    apply propext
    constructor
    · rintro ⟨A, hA, ha⟩
      obtain ⟨R, hR, hTR, _⟩ := hG.inverse_mem T hT
      refine ⟨A * R, hG.mul_mem _ hA _ hR, ?_⟩
      rw [P.l_mul (hr _ hA), ha, ← hBT, mul_assoc, ← P.l_mul (hr T hT), hTR, P.l_one, mul_one]
    · rintro ⟨A, hA, ha⟩
      exact ⟨A * T, hG.mul_mem _ hA _ hT, by rw [P.l_mul (hr _ hA), ha, hBT]⟩
  intro B hB
  exact (hl.apply_eq_of_preconnectedSpace ⟨B, hB⟩ ⟨1, hH.one_mem⟩).mpr ⟨1, hG.one_mem, P.l_one⟩

theorem surjOn_lie_of_local_lift {L : Mat s → Mat r} (hL : AnalyticAt ℂ L 1) (h₀ : L 1 = 1)
    (he : ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ P.l (L B) = B) :
    SurjOn P.l (lie G) (lie H) := by
  rintro X ⟨f, hf₀, hm, hf⟩
  have ha : AnalyticAt ℂ f 0 := by
    change AnalyticAt ℂ (fun z i j => f z i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hf i j).1
  have ht : Tendsto f (𝓝 0) (𝓝 1) := by simpa only [hf₀] using ha.continuousAt.tendsto
  let g := L ∘ f
  have hg : AnalyticAt ℂ g 0 := hL.comp_of_eq ha hf₀
  have h' : ∀ᶠ t in 𝓝 0, g t ∈ G ∧ P.l (g t) = f t := hm.mp (ht.eventually he)
  let Y := deriv g 0
  have hY : HasDerivAt g Y 0 := hg.differentiableAt.hasDerivAt
  refine ⟨Y, ⟨g, by simp only [g, Function.comp_apply, hf₀, h₀], h'.mono (fun _ h => h.1), ?_⟩, ?_⟩
  · change AnalyticAt ℂ (fun z i j => g z i j) 0 at hg
    change HasDerivAt (fun z i j => g z i j) (fun i j => Y i j) 0 at hY
    exact fun i j => ⟨analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg i) j,
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hY i) j).deriv⟩
  have hd := P.l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hY
  have heq : f =ᶠ[𝓝 0] P.l.toContinuousLinearMap ∘ g := h'.mono fun _ h => h.2.symm
  have hX := hd.congr_of_eventuallyEq heq
  change HasDerivAt (fun z i j => f z i j) (fun i j => P.l Y i j) 0 at hX
  exact funext fun i => funext fun j => (hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j).deriv.symm.trans (hf i j).2

end ZilberPink.Coordinates.MTQuotient
