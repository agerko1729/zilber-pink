import ZilberPink.EllipticFactorTuple
import ZilberPink.BBTLegendreClasses

/-!
# Invariance of the elliptic factor classes under equal modular invariants
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts
noncomputable section

theorem related_of_J_eq {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im)
    (he : Delta.J x = Delta.J y) : Related x y := by
  obtain ⟨g,hg⟩ := (Delta.J_eq_iff hy hx).mp he.symm
  refine ⟨CM.modularChange g,?_⟩
  have h : 0 < g.1.det := by rw [g.2]; exact zero_lt_one
  exact (div_eq_iff (CM.row_ne h hx)).mp hg

theorem classes_eq_of_J_eq {I : Type} {u v : I → ℂ} (hu : ∀ i, 0 < (u i).im)
    (hv : ∀ i, 0 < (v i).im) (h : ∀ i, Delta.J (u i) = Delta.J (v i)) :
    classes u = classes v := by
  have hr i := related_of_J_eq (hu i) (hv i) (h i)
  have he (i j : I) : Related (u i) (u j) ↔ Related (v i) (v j) :=
    ⟨fun k => ((hr i).symm.trans k).trans (hr j),fun k => ((hr i).trans k).trans (hr j).symm⟩
  have hq (i : I) : QuadraticSlope (u i) ↔ QuadraticSlope (v i) :=
    ⟨fun k => Delta.quadratic_of_J_eq (hv i) (hu i) k (h i).symm,
     fun k => Delta.quadratic_of_J_eq (hu i) (hv i) k (h i)⟩
  simp only [classes,he,hq]

end
end ZilberPink.Legendre.Factors
