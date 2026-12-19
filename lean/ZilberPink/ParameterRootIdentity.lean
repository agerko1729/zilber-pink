import ZilberPink.ParameterSystemCover

/-!
# Continuing equations from a germ on the chosen component
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open PathCover
variable {B : Type} [TopologicalSpace B] [PreconnectedSpace B] {π f : B → ℂ}

theorem analytic_on_cover (hc : Continuous π) (ho : IsOpenMap π)
    (h : ∀ b, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (π b) ∧ f =ᶠ[𝓝 b] g ∘ π)
    {b : B} (hb : ∀ᶠ x in 𝓝 b, f x = 0) : ∀ x, f x = 0 := by
  let W := interior {x | f x = 0}
  have hW : IsClosed W := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨g,hg,he⟩ := h x
    obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
    let V := Metric.ball (π x) r
    have ha : AnalyticOnNhd ℂ g V := ht
    have hv : ∀ᶠ y in 𝓝 x, π y ∈ V := (hc.tendsto x).eventually (Metric.ball_mem_nhds _ hr)
    obtain ⟨y,⟨hy,he'⟩,hy'⟩ := mem_closure_iff_nhds.mp hx _ (hv.and he.eventually_nhds)
    have hi : ∀ᶠ v in 𝓝 y, f v = 0 := mem_interior_iff_mem_nhds.mp hy'
    have hu : g =ᶠ[𝓝 (π y)] 0 := by
      refine mem_of_superset (ho.image_mem_nhds (hi.and he')) ?_
      rintro _ ⟨v,⟨hh,hv'⟩,rfl⟩
      exact hv'.symm.trans hh
    have hk := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hy hu
    apply mem_interior_iff_mem_nhds.mpr
    exact (hv.and he).mono fun v hh => hh.2.trans (hk hh.1)
  have he : W = univ := IsClopen.eq_univ ⟨hW,isOpen_interior⟩ ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  intro x
  change x ∈ {v | f v = 0}
  exact interior_subset (show x ∈ W by rw [he]; trivial)

namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

def position (x : S.Curve b) : Fin (n+1) → ℂ := Fin.cons (S.toLine b x).val (S.coord b x)

theorem analytic_position (x : S.Curve b) :
    ∃ g : ℂ → Fin (n+1) → ℂ, AnalyticAt ℂ g (S.toLine b x).val ∧
      ∀ᶠ y in 𝓝 x, S.position b y = g (S.toLine b y).val := by
  obtain ⟨h,hg,hk⟩ := S.analytic b x
  refine ⟨fun y => Fin.cons y (h y),analyticAt_pi_iff.mpr ?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact analyticAt_id
    | succ j => exact analyticAt_pi_iff.mp hg j
  exact hk.mono fun _ ha => by rw [position,ha]

theorem identity {g : (Fin (n+1) → ℂ) → ℂ} (hg : ∀ y, AnalyticAt ℂ g y) {x : S.Curve b}
    (hx : ∀ᶠ y in 𝓝 x, g (S.position b y) = 0) : ∀ y, g (S.position b y) = 0 := by
  have hp := (S.component b).1
  refine analytic_on_cover (continuous_subtype_val.comp hp.continuous)
    ((isOpen_punctured P).isOpenMap_subtype_val.comp hp.isOpenMap) ?_ hx
  intro z
  obtain ⟨v,h,k⟩ := S.analytic_position b z
  exact ⟨g ∘ v,(hg _).comp h,k.mono fun _ he => congrArg g he⟩

theorem equations (A : Set (MvPolynomial (Fin (n+1)) ℂ))
    (h : ∀ p ∈ A, ∀ᶠ x in 𝓝 (S.center b), MvPolynomial.eval (S.position b x) p = 0) :
    ∀ x p, p ∈ A → MvPolynomial.eval (S.position b x) p = 0 := by
  intro x p hp
  apply S.identity b (g := fun t => MvPolynomial.eval t p) _ (h p hp) x
  exact fun _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p

end System
end Equation
end
end ZilberPink.Energy.Characters
