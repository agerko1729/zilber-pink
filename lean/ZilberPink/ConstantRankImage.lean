import ZilberPink.ConstantRankProjection

/-!
# An analytic chart for the projected image of a level set
-/

namespace ZilberPink.ConstantRank

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {E F A B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {f : E → F} {g : E → A} {x : E}

/-- An analytic slice through x stays in the fiber of f, has
coordinates Q ∘ g, and covers its entire local g-image. -/
def ImageChart (f : E → F) (g : E → A) (Q : A →L[ℂ] B) (x : E) :=
  ∃ s : B → E, AnalyticAt ℂ s (Q (g x)) ∧ s (Q (g x)) = x ∧
    (∀ᶠ y in 𝓝 (Q (g x)), f (s y) = f x ∧ Q (g (s y)) = y) ∧
    ∀ᶠ y in 𝓝 x, f y = f x → g (s (Q (g y))) = g y

theorem ProductChart.image (h : ProductChart f x) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (Q : A →L[ℂ] B) (hs : ∀ v, ∃ w, fderiv ℂ f x w = 0 ∧ Q (fderiv ℂ g x w) = v)
    (hk : ∀ᶠ t in 𝓝 x, ∀ w, fderiv ℂ f t w = 0 → Q (fderiv ℂ g t w) = 0 → fderiv ℂ g t w = 0) :
    ImageChart f g Q x := by
  haveI := FiniteDimensional.complete ℂ F
  haveI := FiniteDimensional.complete ℂ A
  obtain ⟨P,K,L,G,_,_,_,_,_,hG,hP⟩ := h
  let H := fun y => (f y,g y)
  let R := P.prodMap Q
  have hd : ∀ᶠ t in 𝓝 x, fderiv ℂ H t = (fderiv ℂ f t).prod (fderiv ℂ g t) := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht hu
    exact (ht.differentiableAt.hasFDerivAt.prodMk hu.differentiableAt.hasFDerivAt).fderiv
  have hu : Surjective (P.comp (fderiv ℂ f x)) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact rank_eq_ker _ _ hP.self_of_nhds
  have hv : Surjective (R.comp (fderiv ℂ H x)) := by
    rw [hd.self_of_nhds]
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := hu a
    obtain ⟨v,hv,hw⟩ := hs (b - Q (fderiv ℂ g x u))
    refine ⟨u+v,?_⟩
    change (P (fderiv ℂ f x (u+v)), Q (fderiv ℂ g x (u+v))) = (a,b)
    change P (fderiv ℂ f x u) = a at hu
    rw [map_add,hv,add_zero,hu,map_add,map_add,hw,add_sub_cancel]
  have hker : ∀ᶠ t in 𝓝 x, (R.comp (fderiv ℂ H t)).toLinearMap.ker = (fderiv ℂ H t).toLinearMap.ker := by
    filter_upwards [hP,hk,hd] with t hp ht he
    rw [he]
    apply le_antisymm
    · intro v hh
      have ha : v ∈ (P.comp (fderiv ℂ f t)).toLinearMap.ker := congrArg Prod.fst hh
      exact Prod.ext (hp.le ha) (ht v (hp.le ha) (congrArg Prod.snd hh))
    intro v hh
    exact (congrArg R hh).trans (map_zero _)
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := prescribed (hf.prod hg) R hv hker
  let J := fun b : B => (P (f x),b)
  have hJ : AnalyticAt ℂ J (Q (g x)) := analyticAt_const.prod analyticAt_id
  have ha := h₁.comp_of_eq hJ rfl
  have he : (s ∘ J) (Q (g x)) = x := h₂
  refine ⟨s ∘ J,ha,he,?_,?_⟩
  · have ht : Tendsto (s ∘ J) (𝓝 (Q (g x))) (𝓝 x) := by simpa only [he] using ha.continuousAt.tendsto
    filter_upwards [hJ.continuousAt.eventually h₃,ht.eventually hG] with b hb ht
    exact ⟨ht.symm.trans ((congrArg G (congrArg Prod.fst hb)).trans hG.self_of_nhds),congrArg Prod.snd hb⟩
  filter_upwards [h₄] with y hy hxy
  have ht : g y = g (s (P (f y),Q (g y))) := congrArg Prod.snd hy
  rw [hxy] at ht
  exact ht.symm
end
end ZilberPink.ConstantRank
