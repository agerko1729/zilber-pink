import ZilberPink.ParallelSlices
import ZilberPink.AABConclusion

/-!
# Uniform generation on the punctured parameter planes
-/

namespace ZilberPink.PathCover

open Coordinates PolynomialOpen PrimeChart.ArithmeticProjection Set Function Topology
noncomputable section

variable {d : ℕ} {p : Poly (d+1)}

namespace ParallelSlices
variable (A : ParallelSlices p)

theorem offsets_nonempty : A.offsets.Nonempty := (PrimeChart.frequently_eval_ne A.nonzero 0).exists

theorem homeomorph (a b : A.offsets) : Nonempty (punctured (A.line a).P ≃ₜ punctured (A.line b).P) := by
  haveI : PathConnectedSpace A.offsets := isPathConnected_iff_pathConnectedSpace.mp (pathConnected_polynomial a.property)
  let γ := PathConnectedSpace.somePath a b
  obtain ⟨E,_,h⟩ := transport_over_path A.monic (continuous_subtype_val.comp γ.continuous)
    (fun t => A.good _ (γ t).property)
  have he := (h 1).1
  simp only [comp_apply,γ.source,γ.target] at he
  exact ⟨(E.map 1).subtype (fun t => (he t).symm)⟩

theorem plane_fg (a : A.offsets) (z : punctured (A.line a).P) : Group.FG (FundamentalGroup _ z) := by
  obtain ⟨S,hS,h⟩ := Coordinates.AffineLine.finite_alphabet _ z
  exact Group.fg_iff_monoid_fg.mpr (Monoid.fg_iff.mpr ⟨S,h,hS⟩)

theorem exists_plane_rank : ∃ k, ∀ (a : A.offsets) (z : punctured (A.line a).P),
    letI := A.plane_fg a z
    Group.rank (FundamentalGroup _ z) = k := by
  let b := A.offsets_nonempty.to_subtype.some
  let w := (A.line b).w
  haveI := A.plane_fg b w
  refine ⟨Group.rank (FundamentalGroup _ w),fun a z => ?_⟩
  haveI := A.plane_fg a z
  haveI := pathConnected_punctured (A.line b).P
  obtain ⟨e⟩ := A.homeomorph a b
  let f := loopEquiv (hasBasis_of_isOpen (isOpen_punctured _)) (hasBasis_of_isOpen (isOpen_punctured _)) e z
  exact Group.rank_congr (f.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (e z) w)))

end ParallelSlices
end
end ZilberPink.PathCover
