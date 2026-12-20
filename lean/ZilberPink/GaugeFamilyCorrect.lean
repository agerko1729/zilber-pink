import ZilberPink.GaugeFamilyLift
import ZilberPink.GaugeFamilyGram

/-!
# Removing the form equations by a correction in the monodromy centralizer
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open FormCorrection
variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

/-- In the projected germ the form equations add no obstruction
once the return matrices agree. The correction leaves every
unmarked coordinate unchanged. -/
theorem HodgeChart.correct (hx : IsAlgebraic ℚ x.val) :
    ∀ᶠ a in 𝓝 0, BettiLevel S C W Q e V N a →
      ∃ L : Vec n → Vec n, Tendsto L (𝓝 a) (𝓝 a) ∧ ∀ᶠ t in 𝓝 a,
        H.loops t = H.loops a → BettiLevel S C W Q e V N (L t) ∧ source C (L t) = source C t := by
  have hg := H.regular_metric hx
  have hc : ∀ᶠ t in 𝓝 0, ContinuousAt H.metric t := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((hg i j).analyticAt C.analytic).eventually_analyticAt] with t ht
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ht i j).continuousAt
  obtain ⟨K,hK,h₁,h⟩ := correction H.metric_spec.1
  let T := K ∘ H.metric
  have hU := (parity.nearby hg H.metric_spec.2).and (H.isometric.and H.nearby)
  filter_upwards [good C,hc,eventually_eventually_nhds.mpr hU] with a ha hc hU hL
  obtain ⟨hM,hQ⟩ := (H.level_iff a).mp hL
  have ht : ContinuousAt T a := hK.comp_of_eq hc hQ
  have he : T a = 1 := by rw [show T a = K (H.metric a) from rfl,hQ,h₁]
  obtain ⟨L,hL,hf⟩ := changeMark_lift H.marking ha ht he
  have hh := hc.tendsto
  rw [hQ] at hh
  refine ⟨L,hL,?_⟩
  filter_upwards [hU,hh.eventually h,hf] with t hu hk hf hm
  obtain ⟨hn,hq,hi⟩ := hk hu.1
  change (T t).det ≠ 0 at hn
  have h₀ := hm.trans hM
  refine ⟨(H.level_iff _).mpr ⟨funext fun γ => ?_,?_⟩,hf.2⟩
  · have hp : T t * H.loops t γ = H.loops t γ * T t :=
      hi _ (hu.2.1 γ) (by rw [h₀];exact H.isometric.self_of_nhds γ)
    have hd : H.loops (L t) γ = (T t)⁻¹ * H.loops t γ * T t :=
      return_change hu.2.2.1 hu.2.2.2.1 (T t) hn hf.1 γ
    rw [hd,mul_assoc,← hp,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn),h₀]
  change gramValue _ (C.g (L t)) = _
  rw [hf.1,gram_change]
  exact hq

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
