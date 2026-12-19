import ZilberPink.UpperChartsDeRham
import ZilberPink.UpperChartsBetti
import ZilberPink.ArithmeticPatch

/-!
# Arithmetic patches for the Legendre variation

The comparison is the inverse fundamental matrix on each Betti
patch. In the common coordinates the flag frame is the identity
and the connection is the pullback of the rational system.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace Parameter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ}
    {M : ProjectiveModel X n} (A : Parameter M) {x : X}
    (L : M.ImmersedPlot (whole X) x d)

def arithmeticPatch (i : X) (hi : x ∈ A.charts.patch i)
    (hr : RegularOverAlgebraics (M.chart L.j ∘ L.g) (A.f ∘ L.g)) :
    A.charts.variation.ArithmeticPatch L := by
  have hm : L.g 0 ∈ A.charts.patch i := by rwa [L.center]
  have h := A.horizontal_frame L.plot hm
  have ho : ∀ᶠ t in 𝓝 0, LegendreODE (A.sheet i).sol (A.f (L.g t)) :=
    (L.plot.eventually_of_near (A.charts.openPatch i _ hm)).mono fun _ ht => (A.sheet i).ode_sol ht
  exact {
    i := i
    mem := hi
    S := A.frame i ∘ L.g
    frame := h
    c := A.comparison i ∘ L.g
    analytic := analytic_inverse_frame h.1 (A.det_frame hm)
    invertible := A.det_comparison hm
    deRham := Classical.choice (nonempty_deRham (L.plot.analytic_chart L.chart.self_of_nhds)
      hr (A.nonzero _) (A.ne_one _) ((A.sheet i).analytic_solution hm) (A.det_frame hm) ho)
  }

theorem arithmeticPatch_overlap {i j : X} (hi : x ∈ A.charts.patch i)
    (hr : RegularOverAlgebraics (M.chart L.j ∘ L.g) (A.f ∘ L.g)) {y : X} {e : ℕ}
    (K : M.ImmersedPlot (whole X) y e) (hj : y ∈ A.charts.patch j)
    (hs : RegularOverAlgebraics (M.chart K.j ∘ K.g) (A.f ∘ K.g))
    {t : Vec d} {s : Vec e} (he : L.g t = K.g s) (hit : L.g t ∈ A.charts.patch i)
    (hjt : L.g t ∈ A.charts.patch j) :
    (A.arithmeticPatch L i hi hr).c t * A.charts.transport i j (L.g t) =
      (A.arithmeticPatch K j hj hs).c s := by
  change A.comparison i (L.g t) * _ = A.comparison j (K.g s)
  rw [← he,A.comparison_transition hit hjt]

end Parameter
end
end ZilberPink.Legendre
