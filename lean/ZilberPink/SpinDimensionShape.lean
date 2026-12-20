import ZilberPink.SpinDimensionDefs
import ZilberPink.PermutedIdealLive
import ZilberPink.PermutedBlocksProject
import ZilberPink.NFMass

/-! A rational ternary moving ideal retains its three Hodge indices at ramification points. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Coordinates AffineLine PlaneVariation Matrix Module Set Filter
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

variable {L : Block D.s} {J : LieIdeal ℂ (D.movingLie ℂ)}

theorem supported_shape (hJ : IsAtom J) (hL : Supported D J L) (i : Space P) :
    ∃ (a : Fin 3 → ℤ) (H : ℂ → Mat 3), Shape a ∧ ∀ᶠ t in 𝓝 (coord i),
      line P t ∈ D.moving.variation.patch i ∧ L.atFrame D.moving.variation i a (H t) t := by
  obtain ⟨a,H,hH⟩ := exists_local_frame D J L hJ hL.image hL.kills i (hL.form i)
  have hm := live_near D J L hJ hL.image hL.kills i (hL.form i)
  obtain ⟨t,⟨v,b,T,hv,hT⟩,hy,hf⟩ := (hm.and (hH.filter_mono nhdsWithin_le_nhds)).exists
  have hg := hT.self_of_nhds.1
  have hi := (D.moving.variation.polarized _ _ hy).basis
  have hh (k : Fin 3) : ∃ l, a l = b k := by
    have hu := hg.2.2.maps_piece hg.1.basis hi (b k) (column_in_piece b (T t) k)
    have hp := hf.2.1.maps_piece hi hf.1.basis (b k) hu
    rw [mulVec_mulVec,L.proj.right_inv,one_mulVec] at hp
    apply FixedPart.label_of_nonzero hp
    intro h
    change (T t).col k = 0 at h
    have he := congrArg (T t)⁻¹.mulVec h
    rw [←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1.basis),
      one_mulVec,mulVec_zero] at he
    simpa using congrFun he k
  obtain ⟨K⟩ := Rotation.exists_indices hg.1 hv.shape
  obtain ⟨j,hj⟩ := hh K.i
  obtain ⟨k,hk⟩ := hh K.j
  exact ⟨a,H,shape_of_adjacent hf.1 ⟨j,k,by rw [hj,hk,K.hi,K.hj,zero_add]⟩,hH⟩

theorem supported_frame (hJ : IsAtom J) (hL : Supported D J L) (i : Space P) :
    ∃ F : Dimension.Frame, F.Q = L.Q ∧
      WeightZeroMap L.proj.q D.moving.variation.label (D.moving.variation.H i i) F.label F.H ∧
      WeightZeroMap L.proj.sectionMap F.label F.H D.moving.variation.label (D.moving.variation.H i i) := by
  obtain ⟨a,H,hs,hf⟩ := supported_shape D hJ hL i
  have hh := hf.self_of_nhds.2
  unfold Block.atFrame at hh
  rw [line_coord] at hh
  exact ⟨⟨a,L.Q,H (coord i),hh.1,hs⟩,rfl,hh.2⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
