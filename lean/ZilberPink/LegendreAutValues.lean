import ZilberPink.LegendreAutDescent
import ZilberPink.CorrespondencePointGraph

/-!
# Algebraic values and Taylor coefficients of elliptic correspondences
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PeriodSquare PlaneGraph

theorem PeriodMatch.algebraic_iff {x y : ℂ} (h : PeriodMatch x y) (hx : x ∉ twice) (hy : y ∉ twice) :
    IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y := by
  obtain ⟨G,hx,hy,hr⟩ := graph_of_match hx hy h
  simpa only [hx,hy] using G.algebraic_iff hr

namespace PeriodSquare.Graph

theorem branch_unique {G H : Graph} {T : Mat 2} (ht : T.det ≠ 0)
    (hx : G.x = H.x) (hy : G.y 0 = H.y 0)
    (he : ∀ᶠ t in 𝓝 0, Matches T ((Patch.pick G.x).value (G.x+t)) ((Patch.pick (G.y 0)).value (G.y t)))
    (hf : ∀ᶠ t in 𝓝 0, Matches T ((Patch.pick H.x).value (H.x+t)) ((Patch.pick (H.y 0)).value (H.y t))) :
    G.y =ᶠ[𝓝 0] H.y := by
  let i := Patch.pick (G.y 0)
  have hi : G.y 0 ∈ i.region := mem_pick G.hy
  have hl := (i.analytic_value hi).hasStrictDerivAt.eventually_left_inverse (i.deriv_value_ne hi)
  rw [← hx,← hy] at hf
  have hh : Tendsto H.y (𝓝 0) (𝓝 (G.y 0)) := by rw [hy]; exact H.analytic.continuousAt.tendsto
  filter_upwards [he,hf,G.analytic.continuousAt.tendsto.eventually hl,hh.eventually hl] with t he hf hp hq
  have ha : i.value (G.y t) = i.value (H.y t) := mul_right_cancel₀ (he.denom_ne ht) (he.symm.trans hf)
  rw [ha,hq] at hp
  exact hp.symm

theorem algebraic_derivatives (G : Graph) (hr : G.Rational) (hx : IsAlgebraic ℚ G.x) (n : ℕ) :
    IsAlgebraic ℚ (iteratedDeriv n G.y 0) := by
  have hy := (G.algebraic_iff hr).mp hx
  choose H h₁ h₂ h₃ h₄ h₅ using fun σ : ArithmeticAut => G.conjugate_rational hr σ.toRingEquiv
  choose T hT using h₃
  have he (σ τ : ArithmeticAut) (ht : T σ = T τ) : (H σ).y =ᶠ[𝓝 0] (H τ).y := by
    refine branch_unique (T σ).det_left_ne_zero
      (((h₁ σ).trans (σ.fix hx)).trans ((h₁ τ).trans (τ.fix hx)).symm)
      (((h₂ σ).trans (σ.fix hy)).trans ((h₂ τ).trans (τ.fix hy)).symm) (hT σ) ?_
    rw [ht]
    exact hT τ
  choose u hu using fun t : range T => t.property
  apply algebraic_of_countable_orbit
  apply (countable_range fun t : range T => iteratedDeriv n (H (u t)).y 0).mono
  rintro _ ⟨σ,rfl⟩
  let t : range T := ⟨T σ,σ,rfl⟩
  exact ⟨t,((he (u t) σ (hu t)).iteratedDeriv_eq n).trans (h₄ σ n)⟩

end PeriodSquare.Graph
end
end ZilberPink.Legendre
