import ZilberPink.HiggsScalarLogarithm
import ZilberPink.HiggsScalarTransverse
import ZilberPink.PlaneVariationExistence

/-!
# Horizontal infinitesimal deformations induced by a coefficient derivation
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {B G : ℂ → Mat r}
    (F : Global V (line_curve P)) (δ : ArithmeticDerivation)

structure ArithmeticComparison (B G : ℂ → Mat r) : Prop where
  arithmetic : Equivariant P B
  source : Regular P B
  regular : Regular P G
  ode : Horizontal P B F.connection G
  det : ∀ t ∉ P, (G t).det ≠ 0

structure FieldComparison (G H : ℂ → Mat r) : Prop where
  analytic : ∀ t ∉ P, AnalyticAt ℂ H t
  logarithm : ∀ t ∉ P, IsAlgebraic ℚ t → H t = δ.logMatrix (G t)
  lowers : ∀ x p, Set.MapsTo (Realization.covariant F.connection H (coord x)).mulVec
    (F.realization.filtration x p) (F.realization.filtration x (p-1))

theorem exists_fieldComparison (ha : F.Adapted) (h : ArithmeticComparison F B G) :
    ∃ H, FieldComparison F δ G H := by
  obtain ⟨J,_,hj⟩ := δ.first_regular h.regular
  let H := ratio G J
  let K := Realization.covariant F.connection H
  have hH (t) (ht : t ∉ P) : AnalyticAt ℂ H t :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht).mono fun z hz => (hj _ hz).ratio_smooth (h.det z hz))
  have hl (t) (ht : t ∉ P) (hu : IsAlgebraic ℚ t) : K t ∈ endFiltration V.label 1 (-1) := by
    have hv := (hj _ ht).ratio_deriv hu (h.ode t ht) (δ.kills_equivariant h.arithmetic ht hu) (h.det t ht)
    have he : K t = δ.mat (F.connection t) := by
      change deriv H t = F.connection t * H t - H t * F.connection t + δ.mat (F.connection t) at hv
      unfold K Realization.covariant
      rw [hv]
      abel
    rw [he]
    exact mat_lower (F.realization.lowers_of_adapted (F.adapted_filtration ha) (of t ht))
  refine ⟨H,hH,fun _ ht hu => (hj _ ht).ratio_eq hu,?_⟩
  intro x p
  let t := coord x
  have hv := hH t (coord_notMem x)
  have hA := F.analytic_connection (coord_notMem x)
  have he : ContinuousAt K t := ((hv.deriv.sub (hA.fun_mul hv)).add (hv.fun_mul hA)).continuousAt
  have hk := lower_of_dense he ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)).mono hl)
  rw [F.adapted_filtration ha,F.adapted_filtration ha]
  exact hk p

end
end ZilberPink.ArithmeticDerivation
