import ZilberPink.SpinDimensionSupported
import ZilberPink.PermutedIdealHorizontal
import ZilberPink.ExtensionGeometryMarked

/-! A block filtration in a fixed marking of the moving adjoint, horizontal on every plot. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
  (D : V.MonodromySplit A.smooth z) (J : LieIdeal ℂ (D.movingLie ℂ))
open Permuted (Block)
open PuncturedLine
variable (L : Block D.s) (i : A.X)

def AtFrame (a : Fin 3 → ℤ) (H : A.X → Mat 3) (y : A.X) : Prop :=
  y ∈ D.moving.variation.patch i ∧ Polarized 0 a L.Q (H y) ∧
    WeightZeroMap L.proj.q D.moving.label (D.moving.H i y) a (H y) ∧
    WeightZeroMap L.proj.sectionMap a (H y) D.moving.label (D.moving.H i y)

theorem exists_frame (hJ : IsAtom J) (hL : Supported D J L) :
    ∃ (a : Fin 3 → ℤ) (H : A.X → Mat 3), A.M.Near i (AtFrame D L i a H) := by
  let W := D.moving.variation
  let M := A.M
  have hp : M.Near i (HorizontalExtension.PlotHodgeAt M W.weight W.label (W.Q i) (W.H i)) := by
    apply (W.openPatch i i (W.covers i)).mono
    intro y hy
    refine ⟨W.polarized i y hy,fun d f hf he => ?_⟩
    exact W.transversality i d f hf (hf.eventually_of_near (he.symm ▸ W.openPatch i y hy))
  have hc := HorizontalExtension.continuous_parts A.smooth hp
  have hi : (W.H i i).det ≠ 0 := (W.polarized i i (W.covers i)).basis
  obtain ⟨a,B,hB,hm⟩ := L.exists_frame hi (block_projection D J L hJ hL.image hL.kills (W.covers i))
  let C (j : Fin 3) := L.proj.sectionMap.mulVec (B.col j)
  let F (y : A.X) (j : Fin 3) := (parts W.label (W.H i y) (a j)).mulVec (C j)
  let H (y : A.X) : Mat 3 := fun k j => L.proj.q.mulVec (F y j) k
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
  refine ⟨a,H,hn.mono ?_⟩
  intro y ht
  have hb : Polarized 0 W.label (W.Q i) (W.H i y) := W.polarized i y ht.1
  have hf := block_projection D J L hJ hL.image hL.kills ht.1
  have hh : WeightZeroMap L.proj.sectionMap a (H y) W.label (W.H i y) := by
    refine WeightZeroMap.of_columns ht.2 hb.basis fun j => ?_
    change L.proj.sectionMap.mulVec (L.proj.q.mulVec (F y j)) ∈ _
    rw [mulVec_mulVec]
    apply hf.maps_piece hb.basis hb.basis
    unfold F
    rw [parts_apply]
    exact hodgeComponent_mem ..
  exact ⟨ht.1,L.polarized_frame hb ht.2 (hL.form i) hh,L.quotient_compatible hf hh,hh⟩

theorem plotHodgeAt {a : Fin 3 → ℤ} {H : A.X → Mat 3} (h : A.M.Near i (AtFrame D L i a H)) :
    A.M.Near i (HorizontalExtension.PlotHodgeAt A.M 0 a L.Q H) := by
  refine h.near.mono fun y hy => ⟨hy.self.2.1,?_⟩
  intro d f hf he
  have ht := hf.eventually_of_near (he.symm ▸ hy)
  obtain ⟨S,hS⟩ := D.moving.variation.transversality i d f hf (ht.mono fun _ hv => hv.1)
  refine hS.exists_of_summand L.proj.q L.proj.sectionMap L.proj.right_inv ?_ ?_
  · have h₀ := ht.self_of_nhds
    exact h₀.2.2.2.maps_step h₀.2.1.basis (D.moving.basis _ _ h₀.1)
  exact ht.mono fun t hv => ⟨hv.2.1.basis,hv.2.2.1.maps_step (D.moving.basis _ _ hv.1) hv.2.1.basis⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
