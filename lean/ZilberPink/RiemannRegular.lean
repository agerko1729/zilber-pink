import ZilberPink.RiemannInterpolationRatio
import ZilberPink.RiemannCurveEntries
import ZilberPink.ChartPrime

/-!
# Any continuous map over the line between finite projected curves is regular
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Coordinates
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {P : Finset ℂ}
  (C : M.CurveProjection P) (D : N.CurveProjection P)

theorem regular_of_continuous {g : M.Points → N.Points} (hc : Continuous g)
    (he : ∀ x, project D (g x) = project C x) :
    M.RegularInCharts N (N.value ∘ g ∘ M.point) := by
  classical
  obtain ⟨S⟩ := exists_curve_sheets C
  let u := M.chart C.j ∘ M.value
  have hi : Injective u := by
    intro x y h
    exact congrArg M.point (M.eq_of_chart_eq (C.coord_ne _) (C.coord_ne _) h)
  have hu (j) : S.Controlled (fun x => u x j) := controlled_entry C S continuous_id (fun _ => rfl) j
  have hb (x) : MvPolynomial.eval (u x) C.param = (project C x).val := C.parameter (M.value x)
  intro x
  choose p q hq hp using fun j => S.ratio hi hu C.param hb (controlled_entry D S hc he j) (M.point x)
  let U := ⋂ j, {y | M.rep y C.j ≠ 0 → MvPolynomial.eval (M.chart C.j y) (q j) = 0}ᶜ
  have ho : IsOpen U := isOpen_iInter_of_finite fun j => (M.isClosed_chart_equation C.j (q j)).isOpen_compl
  refine ⟨U,C.j,D.j,p,q,ho,mem_iInter.mpr (fun j h => hq j (h (C.coord_ne x))),?_⟩
  intro y hy
  refine ⟨C.coord_ne y,D.coord_ne _,fun j => ?_⟩
  have hj : MvPolynomial.eval (M.chart C.j y) (q j) ≠ 0 := fun h => mem_iInter.mp hy j (fun _ => h)
  exact ⟨hj,(eq_div_iff hj).mpr (hp j (M.point y)).symm⟩

end
end ZilberPink.RiemannCover
