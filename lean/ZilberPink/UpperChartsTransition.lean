import ZilberPink.UpperChartsPolarized

/-!
# Integral Möbius transitions preserve both Hodge pieces
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (U : UpperCharts M) {i j x : X}

def transport (i j x : X) : Mat 2 := (U.change i j x).map (Int.castRingHom ℂ)

theorem isometry (hi : x ∈ U.patch i) (hj : x ∈ U.patch j) (v w : Vec 2) :
    pairing form ((U.transport i j x).mulVec v) ((U.transport i j x).mulVec w) = pairing form v w := by
  let T := U.transport i j x
  have hd : T.det = 1 := by
    change ((Int.castRingHom ℂ).mapMatrix (U.change i j x)).det = _
    rw [← RingHom.map_det,U.det i j x hi hj,map_one]
  have he : pairing form (T.mulVec v) (T.mulVec w) = T.det * pairing form v w := by
    simp only [alternating,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
    ring
  rwa [hd,one_mul] at he

private theorem maps_slope {τ σ : ℂ} {v : Vec 2} {T : Mat 2} (hv : v 0 = σ*v 1)
    (h : T 0 0*σ + T 0 1 = τ*(T 1 0*σ + T 1 1)) :
    T.mulVec v 0 = τ*T.mulVec v 1 := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv]
  linear_combination v 1 * h

theorem maps_piece (hi : x ∈ U.patch i) (hj : x ∈ U.patch j) (p : ℤ) :
    MapsTo (U.transport i j x).mulVec (piece label (splitting (U.value j x)) p)
      (piece label (splitting (U.value i x)) p) := by
  have hm := U.mobius i j x hi hj
  intro v hv
  rcases piece_cases hv with rfl | rfl | rfl
  · exact (first _ _ _).mpr (maps_slope ((first _ _ _).mp hv) hm)
  · apply (second _ _ _).mpr
    refine maps_slope ((second _ _ _).mp hv) ?_
    simpa [transport,star_mul,mul_comm] using congrArg star hm
  rw [Matrix.mulVec_zero]
  exact zero_in_columnSpace _ _

theorem compatibility (hi : x ∈ U.patch i) (hj : x ∈ U.patch j) (p : ℤ) :
    (U.transport i j x).mulVec '' piece label (splitting (U.value j x)) p =
      piece label (splitting (U.value i x)) p := by
  refine Subset.antisymm (U.maps_piece hi hj p).image_subset fun v hv =>
    ⟨_,U.maps_piece hj hi p hv,?_⟩
  rw [Matrix.mulVec_mulVec,transport,transport,← Matrix.map_mul,U.cocycle i j i x hi hj hi,
    U.id_change i x hi,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]

end UpperCharts

end
end ZilberPink.Coordinates
