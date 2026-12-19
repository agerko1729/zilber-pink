import Mathlib.Topology.Separation.Connected
import ZilberPink.PeriodFactorCofinite
import ZilberPink.AffineLine
import ZilberPink.SPModelObj

/-!
# A nonconstant regular affine coordinate escapes every compact set
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {d : ℕ}

/-- No bound on the degree or dimension of the approaching source is needed. -/
structure ApproachingMap (d : ℕ) where
  A : ModelObj
  f : C(A.M.Points,Vec d)
  j : Fin d
  g : A.X → AffineLine.Space ∅
  regular : A.M.RegularInCharts (AffineLine.model ∅) g
  eq_coord : ∀ t, f t j = AffineLine.coord (g (A.M.value t))
  varies : ∃ t u, f t j ≠ f u j

theorem ApproachingMap.escapes (L : ApproachingMap d) {K : Set (Vec d)} (hk : IsCompact K) :
    ∃ u, L.f u ∉ K := by
  letI := L.A.M.pathConnected_points
  let F := fun t => L.f t L.j
  have hc : Continuous F := (continuous_apply L.j).comp L.f.continuous
  obtain ⟨t,u,htu⟩ := L.varies
  have hi : (range F).Infinite := (isPreconnected_range hc).infinite_of_nontrivial
    ⟨F t,mem_range_self t,F u,mem_range_self u,htu⟩
  have hr : (range L.g)ᶜ.Finite := by
    rcases L.regular.finite_or_cofinite_image (AffineLine.sdim_whole ∅).le isClosed_univ with h | h
    · exfalso
      apply hi ((h.image AffineLine.coord).subset ?_)
      rintro _ ⟨v,rfl⟩
      exact ⟨_,⟨_,mem_univ _,rfl⟩,(L.eq_coord v).symm⟩
    simpa only [image_univ] using h
  by_contra! he
  let p := fun y : Vec d => y L.j
  let T := AffineLine.coord '' (range L.g)ᶜ
  have hT : p '' K ∪ T = univ := by
    apply eq_univ_of_forall
    intro z
    let w := AffineLine.of (F := ∅) z (by simp)
    by_cases h : w ∈ range L.g
    · obtain ⟨a,ha⟩ := h
      refine Or.inl ⟨_,he (L.A.M.point a),?_⟩
      change L.f (L.A.M.point a) L.j = z
      rw [L.eq_coord,L.A.M.value_point,ha]
      rfl
    exact Or.inr ⟨w,h,rfl⟩
  have hb : Bornology.IsBounded (p '' K ∪ T) :=
    ((hk.image (continuous_apply L.j)).union (hr.image AffineLine.coord).isCompact).isBounded
  rw [hT] at hb
  exact NormedSpace.unbounded_univ ℝ ℂ hb
end
end ZilberPink.ComplexGerms
