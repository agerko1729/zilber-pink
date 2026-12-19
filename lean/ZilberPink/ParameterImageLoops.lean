import ZilberPink.ParameterImageCore
import ZilberPink.ZariskiDensity

/-!
# Classical density on the source and finite index on the image
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates ProjectiveModel Topology
namespace ImageCore
variable {A B : ModelObj} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f} (R : ImageCore hf)

theorem dense : DenseRange R.source.regular.onPoints := by
  let H := R.source
  have he : range H.regular.onPoints = A.M.value ⁻¹' ((whole A.X : Set A.X) \ H.Uᶜ) := by
    ext v
    constructor
    · rintro ⟨x,hx⟩
      have hv : A.M.value v ∈ range H.val := ⟨H.B.M.value x,congrArg A.M.value hx⟩
      rw [H.range_val] at hv
      exact ⟨hv.2,not_not.mpr hv.1⟩
    intro hv
    obtain ⟨x,hx⟩ := H.range_val.ge ⟨not_not.mp hv.2,hv.1⟩
    exact ⟨H.B.M.point x,congrArg A.M.point hx⟩
  have hn : ¬ (whole A.X : Set A.X) ⊆ H.Uᶜ := by
    obtain ⟨x,hx,hy⟩ := H.nonempty
    exact fun h => h hy hx
  intro v
  rw [he,A.M.closure_diff H.isOpen.isClosed_compl hn]
  exact mem_univ _

theorem index (u : R.source.B.M.Points) : (FundamentalGroup.map R.regular.onPoints u).range.FiniteIndex :=
  R.regular.finiteIndex_of_denseRange R.onto.denseRange u

theorem commutes (u : R.source.B.M.Points) :
    R.target.regular.onPoints (R.regular.onPoints u) = hf.onPoints (R.source.regular.onPoints u) :=
  congrArg B.M.point (congrFun R.square (R.source.B.M.value u))

end ImageCore

end Equation
end
end ZilberPink.Energy.Characters
