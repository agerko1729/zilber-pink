import ZilberPink.NeatMarkerChange
import ZilberPink.NeatMarkerMonodromy
import ZilberPink.NeatMarkerLambda
import ZilberPink.LegendrePeriod

/-! Principal level four for elliptic parameters with two continuous square roots. -/

namespace ZilberPink.Legendre.Parameter

open NeatMarker Coordinates Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (U : Parameter M)

theorem principal_four_of_roots {a b : X → ℂ}
    (ha : Continuous (a ∘ M.value)) (hb : Continuous (b ∘ M.value))
    (he : ∀ x, a x ^ 2 = U.f x) (hf : ∀ x, b x ^ 2 = 1 - U.f x)
    (z : X) (e : RationalChange 2) (h : e ∈ U.variation.monodromyGroup z) : e.Principal 4 := by
  let F := fun i x => NeatMarker.basis (U.sheet i) (a x) (b x)
  refine U.variation.principal_of_frames F ?_ ?_ z e h
  · intro i x hi
    obtain ⟨hu,hv⟩ := near_signs (i := U.sheet i) hi (he x) (hf x)
    apply (M.eventually_point_iff x (fun y => F i (M.value y) = F i x)).mp
    filter_upwards [(ha.tendsto (M.point x)).eventually hu,(hb.tendsto (M.point x)).eventually hv] with y h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    unfold F NeatMarker.basis
    rw [h₁,h₂]
  intro i j x hi hj
  exact congrArg Units.val (transition_basis (i := U.sheet i) (j := U.sheet j) (he x) (hf x) hi hj)

theorem principal_four {s : X → ℂ} (hc : Continuous (s ∘ M.value)) (he : ∀ x, U.f x = lam (s x))
    (z : X) (e : RationalChange 2) (h : e ∈ U.variation.monodromyGroup z) : e.Principal 4 := by
  have hn (x : X) : lam (s x) ≠ 0 := (he x) ▸ U.nonzero x
  let a := fun x => 2*s x / (1+s x^2)
  let b := fun x => (1-s x^2) / (1+s x^2)
  have ha : Continuous (a ∘ M.value) :=
    (continuous_const.mul hc).div (continuous_const.add (hc.pow 2)) fun y => denominator_ne (hn (M.value y))
  have hb : Continuous (b ∘ M.value) :=
    (continuous_const.sub (hc.pow 2)).div (continuous_const.add (hc.pow 2)) fun y => denominator_ne (hn (M.value y))
  exact U.principal_four_of_roots ha hb (fun x => (square _).trans (he x).symm)
    (fun x => (square_complement (hn x)).trans (by rw [he x])) z e h

end
end ZilberPink.Legendre.Parameter
