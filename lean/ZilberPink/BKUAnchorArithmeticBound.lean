import ZilberPink.BKUAnchorGain
import ZilberPink.PairProjectorFinite

/-!
# Projector denominators over arithmetic drops

Strict defect drops on the arithmetic envelope give strict orbit
drops on each component of their intersection with the input.
Finiteness of the arithmetic optima on that one envelope gives
a single denominator bound for the whole union.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {L : List (WeightedVariation B.M w)} {Y : Subvariety B.X}

theorem Bound.union {S T : Set B.X} (hs : Bound (B:=B) L Y S) (ht : Bound (B:=B) L Y T) :
    Bound (B:=B) L Y (S ∪ T) := by
  obtain ⟨m,hm⟩ := hs
  obtain ⟨n,hn⟩ := ht
  refine ⟨max m n,fun x hx => ?_⟩
  rcases hx with h | h
  · exact (hm x h).mono (le_max_left _ _)
  · exact (hn x h).mono (le_max_right _ _)

theorem Bound.biUnion {I : Type*} {S : Set I} (hs : S.Finite) {T : I → Set B.X}
    (h : ∀ i ∈ S, Bound (B:=B) L Y (T i)) : Bound (B:=B) L Y (⋃ i ∈ S, T i) := by
  letI : Finite S := hs.to_subtype
  let n := fun i : S => (h i.val i.property).choose
  obtain ⟨N,hN⟩ := (finite_range n).bddAbove
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  exact ((h i hi).choose_spec x hx).mono (hN (mem_range_self (⟨i,hi⟩ : S)))

variable (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X)

def fromArithmetic : Set B.X :=
  {x ∈ (Y : Set B.X) | ∃ Z ≤ hb.envelope Y, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ∧
    (sum L).V.data.e Z < (sum L).V.data.e (hb.envelope Y) ∧ x ∈ (Z : Set B.X)}

theorem bound_inter_arithmetic {Z : Subvariety B.X}
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X))
    (hr : (sum L).V.data.a Z < (sum L).V.data.a (hb.envelope Y)) :
    Bound (B:=B) L Y ((Y : Set B.X) ∩ (Z : Set B.X)) := by
  letI := B.M.noetherian
  obtain ⟨S,hs,hc,hi,he⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
    (Y.isClosed.inter Z.isClosed)
  rw [he,sUnion_eq_biUnion]
  apply Bound.biUnion hs
  intro T hT
  let W : Subvariety B.X := ⟨T,hi T hT,hc T hT⟩
  have ht : T ⊆ (Y : Set B.X) ∩ (Z : Set B.X) := he.symm ▸ subset_sUnion_of_mem hT
  have hy : W ≤ Y := ht.trans inter_subset_left
  have hz : W ≤ Z := ht.trans inter_subset_right
  have hm := (sum L).V.domain_mono (hb.envelope_le ha hz)
  have hn := (sum L).V.envelope_contraction (B:=B) hb hy
  exact of_orbit_drop (B:=B) (L:=L) hy (by omega)

theorem exists_finite_fromArithmetic
    (hf : (optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    ∃ F : Set (Subvariety B.X), F.Finite ∧
      (∀ Z ∈ F, Z ∈ optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y)) ∧
        (sum L).V.data.e Z < (sum L).V.data.e (hb.envelope Y)) ∧
      fromArithmetic hb L Y = ⋃ Z ∈ F, (Y : Set B.X) ∩ (Z : Set B.X) := by
  let F := {Z ∈ optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y)) |
    (sum L).V.data.e Z < (sum L).V.data.e (hb.envelope Y)}
  refine ⟨F,hf.subset (fun _ h => h.1),fun _ h => h,?_⟩
  ext x
  constructor
  · rintro ⟨hx,Z,hZ,ha,hd,hxZ⟩
    obtain ⟨W,hW,hle,hw⟩ := (sum L).V.exists_arithmetic_optimum (A:=(hb.envelope Y : Set B.X)) (Z:=Z) ⟨hZ,ha⟩
    exact mem_iUnion₂.mpr ⟨W,⟨hW,hw.trans_lt hd⟩,hx,hle hxZ⟩
  intro h
  obtain ⟨Z,⟨hz,hd⟩,hx,hxZ⟩ := mem_iUnion₂.mp h
  exact ⟨hx,Z,hz.1.1,hz.1.2,hd,hxZ⟩

theorem isClosed_fromArithmetic
    (hf : (optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    IsClosed (fromArithmetic hb L Y) := by
  obtain ⟨F,hF,_,he⟩ := exists_finite_fromArithmetic hb L Y hf
  rw [he]
  exact hF.isClosed_biUnion fun Z _ => Y.isClosed.inter Z.isClosed

theorem bound_fromArithmetic
    (hf : (optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    Bound (B:=B) L Y (fromArithmetic hb L Y) := by
  obtain ⟨F,hF,h,he⟩ := exists_finite_fromArithmetic hb L Y hf
  rw [he]
  apply Bound.biUnion hF
  intro Z hZ
  obtain ⟨hz,hd⟩ := h Z hZ
  have hm := (sdim_strictMono B.smooth.1).monotone (show Z ≤ hb.envelope Y from hz.1.1)
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim] at hd
  exact bound_inter_arithmetic hb L Y hz.1.2 (by omega)

end
end ZilberPink.Coordinates.PairProjector
