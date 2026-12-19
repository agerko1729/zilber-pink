import ZilberPink.ADCEquations
import ZilberPink.ADCRatio
import ZilberPink.RegularRelations
import ZilberPink.ChartSpecialization

/-!
# Specializing an arithmetic scalar graph

A denominator nonzero at the prescribed point works at
all specializations over the algebraic numbers where it
stays nonzero. In particular this gives the germ on a
plot in the arithmetic closure of the point.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Specialization
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
  {f : X → ℂ} {j : Fin n} {x : X} {u : Vec d → X}

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

theorem ScalarEquations.ratio_at (h : M.ScalarEquations f ι) (hj : M.rep x j ≠ 0) :
    ∃ a b : MvPolynomial (Fin n) K, Specialization.value (M.chart j x) b ≠ 0 ∧ ∀ y, M.rep y j ≠ 0 →
      Specialization.Specializes (M.chart j x) (M.chart j y) → Specialization.value (M.chart j y) b ≠ 0 →
        f y = Specialization.value (M.chart j y) a / Specialization.value (M.chart j y) b := by
  obtain ⟨E,hE⟩ := h j
  let e := fun y => Specialization.value (M.chart j y)
  exact ratio_of_uniqueness (RingHom.id ℂ) (e x) (f x) e f (A := {y | M.rep y j ≠ 0}) ⟨x,hj,le_rfl⟩
    (fun y hy w hw => (hE y hy w).mpr fun q hq => hw q ((hE x hj _).mp rfl q hq))

theorem ScalarEquations.regular_of_specializes (h : M.ScalarEquations f ι) (hj : M.rep (u 0) j ≠ 0)
    (hc : ContinuousAt (M.chart j ∘ u) 0)
    (he : ∀ᶠ t in 𝓝 0, M.rep (u t) j ≠ 0 ∧ Specialization.Specializes (M.chart j (u 0)) (M.chart j (u t))) :
    RegularOverAlgebraics (M.chart j ∘ u) (f ∘ u) := by
  obtain ⟨a,b,hb,hh⟩ := h.ratio_at hj
  have hn := ((Specialization.continuous_value b).continuousAt.comp hc).eventually_ne hb
  refine ⟨a,b,?_⟩
  filter_upwards [he,hn] with t ht h'
  exact ⟨h',hh _ ht.1 ht.2 h'⟩

theorem regular_of_arithmetic_graph
    (hf : Chow.DefinedOverAlgebraics (M.segre (AffineLine.model ∅)).chow (M.scalarGraph f))
    (hu : M.Plot u) (hj : M.rep (u 0) j ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, u t ∈ M.arithmeticClosure {u 0}) :
    RegularOverAlgebraics (M.chart j ∘ u) (f ∘ u) := by
  apply (scalarEquations_of_definedOverAlgebraics hf).regular_of_specializes hj (hu.analytic_chart hj).continuousAt
  filter_upwards [he,hu.eventually_of_near (M.near_of_isOpen (M.isOpen_chartDomain j) hj)] with t ht h'
  exact ⟨h',(M.mem_arithmeticClosure_iff_chart hj h').mp ht⟩

end ZilberPink.Coordinates.ProjectiveModel
