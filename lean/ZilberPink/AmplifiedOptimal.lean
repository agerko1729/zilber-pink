import ZilberPink.AmplifiedDrop

/-!
# Transferring point optimality from a closed input to a whole smooth base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

variable {B T : ModelObj} {f : B.X → T.X} (hf : B.M.RegularInCharts T.M f)
    (W : WeightedVariation T.M 1) {L : List (WeightedVariation B.M 1)}
    (hL : WeightedVariation.pullback hf W ∈ L)

include hL in
theorem lift_optimal {Y : Subvariety T.X} {x : B.X}
    (ho : point (f x) ∈ optima W.V.data.e (inside (Y : Set T.X)))
    (h : ∀ Z : Subvariety B.X, x ∈ (Z : Set B.X) →
      (f '' (Z : Set B.X) ⊆ Y ∧ InjOn f (Z : Set B.X)) ∨
        sdim (whole B.X) < (WeightedVariation.sum L).V.data.a Z - (WeightedVariation.sum L).V.pointOrbitRank x) :
    point x ∈ optima (WeightedVariation.sum L).V.data.e univ := by
  refine ⟨mem_univ _,fun Z _ hlt => ?_⟩
  rw [Variation.source_defect_point,Variation.source_defect_sdim]
  rcases h Z (hlt.le rfl) with ⟨hm,hi⟩|ha
  · have hd := hf.sdim_imageClosure_eq_of_injOn Z hi
    have hp := sdim_strictMono B.smooth.1 hlt
    rw [B.point_dim] at hp
    let C := hf.imageClosure Z
    have hsub : C ≤ Y := closure_minimal hm Y.isClosed
    have he : point (f x) ≤ C := singleton_subset_iff.mpr (subset_closure ⟨x,hlt.le rfl,rfl⟩)
    have hn : point (f x) ≠ C := fun h' => by
      change sdim C = sdim Z at hd
      rw [← h',T.point_dim] at hd
      omega
    have hb := ho.2 _ hsub (lt_of_le_of_ne he hn)
    rw [W.V.source_defect_point,Variation.source_defect_sdim] at hb
    have hh := sum_increment hf W hL (show x ∈ (Z : Set B.X) from hlt.le rfl)
    dsimp only [C] at hb
    omega
  have hb := (sdim_strictMono B.smooth.1).monotone (le_whole Z)
  omega

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
