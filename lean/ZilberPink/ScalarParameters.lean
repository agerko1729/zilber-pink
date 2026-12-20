import ZilberPink.ScalarPatch
import ZilberPink.NeatTranslateInverse
import ZilberPink.AffineMarkerBase

/-!
# A tuple of Legendre variations on the smaller open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

abbrev base := A.openPart (F.open_source v)

def incl : (F.base v).X → A.X := Subtype.val

theorem regular : (F.base v).M.RegularInCharts A.M (F.incl v) :=
  (A.M.sameCoordinates_restrictOpen (F.open_source v)).regular

theorem dense : DenseRange (F.incl v) := by
  change Dense (range (Subtype.val : F.source v → A.X))
  rw [Subtype.range_val]
  exact (F.open_source v).dense (Set.nonempty_coe_sort.mp inferInstance)

def t (i : Fin (A.n+1)) (x : (F.base v).X) := F.scalar (F.incl v x) i

theorem chart_ne (x : (F.base v).X) : (F.base v).M.rep x F.j ≠ 0 := x.property.1.1

theorem continuous_t (i : Fin (A.n+1)) : Continuous (F.t v i ∘ (F.base v).M.value) := by
  let B := F.base v
  have h : Continuous (B.M.chart F.j ∘ B.M.value) :=
    continuous_iff_continuousAt.mpr fun u => B.M.continuousAt_chart (F.chart_ne v (B.M.value u))
  cases i using Fin.cases
  · exact (F.p.continuous_eval.comp h).inv₀ (fun u => (B.M.value u).property.1.2)
  · rename_i j
    exact (continuous_apply j).comp h

theorem analytic_t (i : Fin (A.n+1)) {d : ℕ} {g : Vec d → (F.base v).X} (hg : (F.base v).M.Plot g) :
    AnalyticAt ℂ (F.t v i ∘ g) 0 := by
  have h := analyticAt_pi_iff.mp (hg.analytic_chart (F.chart_ne v (g 0)))
  cases i using Fin.cases
  · exact (AnalyticAt.aeval_mvPolynomial h F.p).inv (g 0).property.1.2
  · exact h _

def g (i : Index A) (x : (F.base v).X) := F.shift v x.val i

theorem continuous_g (i : Index A) : Continuous (F.g v i ∘ (F.base v).M.value) :=
  (F.continuous_t v i.1).add continuous_const

def parameter (i : Index A) : Legendre.Parameter (F.base v).M where
  f := fun x => lam (F.g v i x)
  nonzero x := (x.property.2 i).1
  ne_one x := (x.property.2 i).2
  continuous := continuous_iff_continuousAt.mpr fun u =>
    (diff (((F.base v).M.value u).property.2 i)).1.continuousAt.comp_of_eq
      (show ContinuousAt (F.g v i ∘ (F.base v).M.value) u from (F.continuous_g v i).continuousAt) rfl
  analytic _ w hw := by
    have h : AnalyticAt ℂ (F.g v i ∘ w) 0 := (F.analytic_t v i.1 hw).add analyticAt_const
    exact (diff ((w 0).property.2 i)).1.comp_of_eq h rfl

end ScalarChart
end
end ZilberPink.Coordinates
