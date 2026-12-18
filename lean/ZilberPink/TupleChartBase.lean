import ZilberPink.LocalChart
import ZilberPink.TupleSpecialization

/-!
# Local charts of relations among complex coordinates

Coordinates projected by the index list give the local parameters,
centered at zero. Adding an unrestricted coordinate adds one parameter.
Adding a coordinate given by an analytic graph preserves the number
of parameters.
-/

namespace ZilberPink.Specialization

open Coordinates Filter
open scoped Topology

variable {n d : ℕ}

/-- A holomorphic parametrization of the relation locus near its
central tuple, with inverse given by a coordinate projection. -/
structure Chart (x : Vec n) (d : ℕ) where
  idx : Fin d → Fin n
  g : Vec d → Vec n
  analytic : AnalyticAt ℂ g 0
  center : g 0 = x
  coords : ∀ᶠ t in 𝓝 (0 : Vec d), g t ∘ idx = x ∘ idx + t
  lands : ∀ᶠ t in 𝓝 (0 : Vec d), Specializes x (g t)
  recover : ∀ᶠ y in 𝓝 x, Specializes x y → g (y ∘ idx - x ∘ idx) = y

/-- The leading coordinate is unrestricted over all specializations
of the remaining coordinates. -/
def Free (z : ℂ) (x : Vec n) : Prop :=
  ∀ (w : ℂ) (y : Vec n), Specializes (Fin.cons z x) (Fin.cons w y) ↔ Specializes x y

/-- Locally the leading coordinate is the graph of a function of
the remaining coordinates on their relation locus. -/
def OnGraph (z : ℂ) (x : Vec n) (f : Vec n → ℂ) : Prop :=
  ∀ᶠ t : ℂ × Vec n in 𝓝 (z, x),
    Specializes (Fin.cons z x) (Fin.cons t.1 t.2) ↔ Specializes x t.2 ∧ t.1 = f t.2

namespace Chart

private def toLocal {x : Vec n} (c : Chart x d) :
    LocalChart {y | Specializes x y} x d :=
  ⟨c.idx, c.g, c.analytic, c.center, c.coords, c.lands, c.recover⟩

private def fromLocal {x : Vec n} (c : LocalChart {y | Specializes x y} x d) :
    Chart x d :=
  ⟨c.idx, c.g, c.analytic, c.center, c.coords, c.lands, c.recover⟩

/-- The empty tuple has a zero-dimensional chart. -/
def empty (x : Vec 0) : Chart x 0 :=
  fromLocal (LocalChart.empty (show Specializes x x from fun _ hp => hp))

variable {z : ℂ} {x : Vec n} (c : Chart x d)

/-- Use the unrestricted leading coordinate as a new parameter. -/
noncomputable def free (hf : Free z x) : Chart (Fin.cons z x) (d + 1) :=
  fromLocal (c.toLocal.withFree hf)

/-- Lift the chart of the tail to an analytic graph. -/
noncomputable def graph {f : Vec n → ℂ} (ha : AnalyticAt ℂ f x)
    (h₀ : f x = z) (hf : OnGraph z x f) : Chart (Fin.cons z x) d :=
  fromLocal (c.toLocal.withGraph ha h₀ hf)

end Chart
end ZilberPink.Specialization
