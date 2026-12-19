import ZilberPink.CorrespondenceRankChange
import ZilberPink.PartialTransport

/-!
# Continuing a complex projective period match along an arbitrary path
-/

namespace ZilberPink.Legendre

open Coordinates Set Filter unitInterval
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x y : X} {A B : UpperCharts M} {T : Mat 2}

private theorem change_eq (a b u v : RationalChange 2) (T : Mat 2) :
    b.l * (v.l * T * u.v) = ((b.comp v).l * T * (a.comp u).v) * a.l := by
  change _ = (b.l * v.l * T * (u.v * a.v)) * a.l
  simp only [mul_assoc,a.vl,mul_one]

theorem MatchGerm.along (h : MatchGerm A B T x x) (hs : M.Smooth) (γ : Path (M.point x) (M.point y)) :
    MatchGerm A B ((B.variation.transportChange γ).l * T * (A.variation.transportChange γ).v) y y := by
  let a := fun t : I => M.value (γ t)
  let F := fun t => (B.variation.transportAlong γ t).l * T * (A.variation.transportAlong γ t).v
  let P := fun t => MatchGerm A B (F t) (a t) (a t)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    obtain ⟨L⟩ := hs.2.exists_local_plot (a t)
    have hh : ∀ᶠ z in 𝓝 (γ t), MatchGerm A B (F t) (a t) (M.value z) ↔ P t :=
      (M.eventually_point_iff (a t) _).mpr (near_matchGerm A B (F t) L)
    filter_upwards [A.variation.transportAlong_near γ t,B.variation.transportAlong_near γ t,
      (γ.continuous.tendsto t).eventually hh] with u hu hv he
    obtain ⟨hu,hu'⟩ := hu
    obtain ⟨hv,hv'⟩ := hv
    refine propext ((matchGerm_change (T := F t) (U := F u) hu hv ?_).trans he)
    unfold F
    rw [← hu',← hv']
    exact change_eq _ _ _ _ _
  have h₀ : F 0 = T := by
    simp [F,RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have h₁ : F 1 = (B.variation.transportChange γ).l * T * (A.variation.transportChange γ).v := by
    simp [F]
  have he := hl.apply_eq_of_preconnectedSpace 0 1
  simp only [P,a,Path.source,Path.target,ProjectiveModel.value_point,h₀,h₁] at he
  exact he.mp h

end
end ZilberPink.Legendre
