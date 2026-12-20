import ZilberPink.PermutedIdealInvariant
import ZilberPink.PermutedIdealFrame
import ZilberPink.ExtensionGeometryMarked

/-! Near a mark the compatible ternary splittings can use the same labels. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open PuncturedLine PlaneVariation

theorem exists_local_frame (L : Block D.s) (hJ : IsAtom J) (he : L.image = D.idealCoordinates J)
    (hk : ∀ u ∈ D.idealCoordinates J.killingCompl, L.proj.q.mulVec u = 0) (i : Space P)
    (hQ : ∀ u v, pairing L.Q u v =
      pairing (D.moving.variation.Q i) (L.proj.sectionMap.mulVec u) (L.proj.sectionMap.mulVec v)) :
    ∃ (a : Fin 3 → ℤ) (H : ℂ → Mat 3), ∀ᶠ t in 𝓝 (coord i),
      line P t ∈ D.moving.variation.patch i ∧ L.atFrame D.moving.variation i a (H t) t := by
  let W := D.moving.variation
  let M := model P
  have hp : M.Near i (HorizontalExtension.PlotHodgeAt M W.weight W.label (W.Q i) (W.H i)) := by
    apply (W.openPatch i i (W.covers i)).mono
    intro y hy
    refine ⟨W.polarized i y hy,fun d f hf he => ?_⟩
    exact W.transversality i d f hf (hf.eventually_of_near (he.symm ▸ W.openPatch i y hy))
  have hc := HorizontalExtension.continuous_parts (smooth P) hp
  have hi : (W.H i i).det ≠ 0 := (W.polarized i i (W.covers i)).basis
  obtain ⟨a,B,hB,hm⟩ := L.exists_frame hi (block_projection D J L hJ he hk (W.covers i))
  let C (j : Fin 3) := L.proj.sectionMap.mulVec (B.col j)
  let F (y : Space P) (j : Fin 3) := (parts W.label (W.H i y) (a j)).mulVec (C j)
  let H (y : Space P) : Mat 3 := fun k j => L.proj.q.mulVec (F y j) k
  have hF (j : Fin 3) : F i j = C j := by
    have hj : C j ∈ piece W.label (W.H i i) (a j) := hm.maps_piece hB hi _ (column_in_piece a B j)
    exact (parts_piece hi hj _).trans (if_pos rfl)
  have hH : H i = B := by
    ext k j
    change L.proj.q.mulVec (F i j) k = _
    rw [hF,show C j = _ from rfl,mulVec_mulVec,L.proj.right_inv,one_mulVec]
    rfl
  have hU : ContinuousAt (H ∘ M.value) (M.point i) := by
    refine continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun j => ?_
    have hv : Continuous (fun T : Mat D.s => L.proj.q.mulVec (T.mulVec (C j))) :=
      continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)
    exact continuousAt_pi.mp (hv.continuousAt.comp (continuousAt_pi.mp hc (a j))) k
  have hd : M.Near i (fun y => (H y).det ≠ 0) := (M.eventually_point_iff i _).mp
    ((continuous_id.matrix_det.continuousAt.comp hU).eventually_ne (show (H i).det ≠ 0 by rwa [hH]))
  have hn := (W.openPatch i i (W.covers i)).and hd
  refine ⟨a,H ∘ line P,?_⟩
  filter_upwards [(line_curve P).near (coord_notMem i) (by rw [line_coord];exact hn)] with t ht
  let y := line P t
  have hb : Polarized 0 W.label (W.Q i) (W.H i y) := W.polarized i y ht.1
  have hf := block_projection D J L hJ he hk ht.1
  have hh : WeightZeroMap L.proj.sectionMap a (H y) W.label (W.H i y) := by
    refine WeightZeroMap.of_columns ht.2 hb.basis fun j => ?_
    change L.proj.sectionMap.mulVec (L.proj.q.mulVec (F y j)) ∈ _
    rw [mulVec_mulVec]
    apply hf.maps_piece hb.basis hb.basis
    unfold F
    rw [parts_apply]
    exact hodgeComponent_mem ..
  exact ⟨ht.1,L.polarized_frame hb ht.2 hQ hh,L.quotient_compatible hf hh,hh⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
