import ZilberPink.TransvectionCurve
import ZilberPink.TransvectionGeneric
import ZilberPink.TransvectionAxis
import ZilberPink.MLLieAdjoint

/-!
# Independent unipotent loops generate both trace-zero Lie algebras
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum Transvection
open scoped ComplexOrder
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M 2) (hw : V.weight = W.weight) (hs : M.Smooth) {x y : X}
    (hx : V.HasUnipotentLoop W x) (hy : W.HasUnipotentLoop V y) (z : X)

include hs hx hy in
theorem independent_unipotent_lie :
    lieSpace ((V.directSum W hw).rational_algebraicMonodromy z) = traceBlocks 2 2 := by
  let U := V.directSum W hw
  let L := lieSpace (U.rational_algebraicMonodromy z)
  have hl : L ≤ traceBlocks 2 2 :=
    (U.monodromy_ideal hs z).1.trans (V.directSum_derived_le W hw z hs)
  have hel (b : Bool) (γ : Path (M.point z) (M.point z)) (N : Mat 2)
      (he : (U.transportChange γ).l - 1 = place 2 b N) (hn : N ≠ 0) (hn' : N^2 = 0) :
      L.comap (place 2 b) = traceless 2 := by
    have hp : (place 2 b N)^2 = 0 := by rw [pow_two,← place_mul,← pow_two,hn',map_zero]
    have hm : 1 + place 2 b N ∈ U.algebraicMonodromy z := by
      rw [← he,add_sub_cancel]
      exact mem_matrixClosure _ ⟨γ,rfl⟩
    have hN : place 2 b N ∈ L := (U.rational_algebraicMonodromy z).squareZero_mem_lie hm hp
    let A := weilForm V.weight V.label (V.Q z) (V.H z z)
    let B := weilForm W.weight W.label (W.Q z) (W.H z z)
    have hA : A.PosDef := weil_posDef (V.polarized z z (V.covers z))
    have hB : B.PosDef := weil_posDef (W.polarized z z (W.covers z))
    have hC : ∀ S ∈ L, ∀ T ∈ L, S*T-T*S ∈ L :=
      fun _ ht _ hu => (U.rational_algebraicMonodromy z).commutator_mem_lie ht hu
    apply axis_full hl hC hA hB _ b hn hn' hN
    intro S hS
    obtain ⟨T,hT,he⟩ := U.exists_lie_monodromy_adjoint (U.normalMonodromy_smooth hs z) hS
    rw [V.directSum_weilForm] at he
    exact ⟨T,hT,he⟩
  have hL : L.comap (place 2 true) = traceless 2 := by
    obtain ⟨γ,he,hn,hq⟩ := (V.hasUnipotentLoop_iff_path W).mp (hx.change_point z)
    refine hel true γ _ ?_ (sub_ne_zero.mpr hn) hq
    rw [V.directSum_transport,he,← block_one (r := 2) (s := 2) (R := ℂ),block_sub,sub_self,place_left]
  have hR : L.comap (place 2 false) = traceless 2 := by
    obtain ⟨γ,he,hn,hq⟩ := (W.hasUnipotentLoop_iff_path V).mp (hy.change_point z)
    refine hel false γ _ ?_ (sub_ne_zero.mpr hn) hq
    rw [V.directSum_transport,he,← block_one (r := 2) (s := 2) (R := ℂ),block_sub,sub_self,place_right]
  refine le_antisymm hl ?_
  rintro _ ⟨⟨A,B⟩,rfl⟩
  change block A.val B.val ∈ L
  rw [← place_add]
  exact L.add_mem (hL.ge A.property) (hR.ge B.property)

include hs hx hy in
theorem independent_unipotent_derived :
    derivedSpan ((V.directSum W hw).genericGroup z) = lieSpace ((V.directSum W hw).rational_algebraicMonodromy z) := by
  refine le_antisymm ?_ ((V.directSum W hw).monodromy_ideal hs z).1
  rw [V.independent_unipotent_lie W hw hs hx hy z]
  exact V.directSum_derived_le W hw z hs

include hs hx hy in
theorem independent_unipotent_dimension : (V.directSum W hw).monodromyDimension z = 6 := by
  rw [monodromyDimension,V.independent_unipotent_lie W hw hs hx hy z,finrank_traceBlocks]

end
end ZilberPink.Coordinates.Variation
