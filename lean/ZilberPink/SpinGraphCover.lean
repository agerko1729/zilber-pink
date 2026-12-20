import ZilberPink.PointRealizationRepresentation

/-!
# Orbit matches with independent markings
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set
noncomputable section

variable {A B : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)
variable {i x : A.X} {j y : B.X}

theorem orbitMatch_marked_representation {φ : Mat W.r → Mat V.r}
    (hi : x ∈ V.V.patch i) (hj : y ∈ W.V.patch j)
    (h : RegularHom (W.V.markedGroup j y) φ)
    (he : ∀ z ≠ 0, φ (torusOperator W.V.weight W.V.label (W.V.H j y) z) =
      torusOperator V.V.weight V.V.label (V.V.H i x) z) : V.OrbitMatch W x y := by
  let C := A.product B
  let b : C.X := ⟨x,y⟩
  let c : C.X := ⟨i,j⟩
  let P : WeightedVariation C.M w := pullback (A.M.regular_fst B.M) V
  let Q : WeightedVariation C.M w := pullback (A.M.regular_snd B.M) W
  let R := P.plus Q
  have hh : Q.V.ChartRepresentation R.V c c (fun T => HodgeSum.block (φ T) T) b := by
    have hf : RegularHom (W.V.markedGroup j y) id :=
      (TensorExpr.standard (r := W.r)).regularHom (W.V.markedGroup_rational hj)
    refine ⟨hj,⟨hi,hj⟩,h.sumMatrix hf,fun z hz => ?_⟩
    change HodgeSum.block (φ (torusOperator W.V.weight W.V.label (W.V.H j y) z))
      (torusOperator W.V.weight W.V.label (W.V.H j y) z) =
      torusOperator V.V.weight (Fin.append V.V.label W.V.label) (HodgeSum.block (V.V.H i x) (W.V.H j y)) z
    rw [he z hz,HodgeSum.torus_block _ _ _ (V.V.polarized _ _ hi).basis
      (W.V.polarized _ _ hj).basis,W.weight.trans V.weight.symm]
  have hq : R.V.LocalHodgeRepresentation Q.V :=
    (P.V.directSum_quotient_right Q.V (P.weight.trans Q.weight.symm)).representation
  obtain ⟨_,_,_,hg⟩ := hq b
  exact le_antisymm (hh.pointOrbitRank_le (A := C)) (hg.self.pointOrbitRank_le (A := C))

theorem orbitMatch_marked_tensor {t : ℕ} (T : TensorExpr W.r t) (P : RationalSubquotient t V.r)
    (hi : x ∈ V.V.patch i) (hj : y ∈ W.V.patch j)
    (he : ∀ z ≠ 0, P.Intertwines (T.action (torusOperator W.V.weight W.V.label (W.V.H j y) z))
      (torusOperator V.V.weight V.V.label (V.V.H i x) z)) : V.OrbitMatch W x y := by
  let C := A.product B
  let b : C.X := ⟨x,y⟩
  let c : C.X := ⟨i,j⟩
  let U : WeightedVariation C.M w := pullback (A.M.regular_fst B.M) V
  let Q : WeightedVariation C.M w := pullback (A.M.regular_snd B.M) W
  have hh : Q.V.ChartTensorSubquotient U.V c c T P b := ⟨hj,hi,he⟩
  exact V.orbitMatch_marked_representation W hi hj hh.representation.2.2.1 hh.representation.2.2.2

theorem countable_cover_orbitMatch (hn : W.V.pointOrbitRank y < V.V.pointOrbitRank x) :
    ∃ S : Set (Subvariety (A.product B).X), S.Countable ∧ whole (A.product B).X ∉ S ∧
      ∀ u v, V.OrbitMatch W u v → (⟨u,v⟩ : (A.product B).X) ∈ locus S := by
  let D := A.product B
  let J := (V.externalPair W).V
  let P : WeightedVariation D.M w := pullback (A.M.regular_fst B.M) V
  let Q : WeightedVariation D.M w := pullback (A.M.regular_snd B.M) W
  let H := {C ∈ J.data.special | J.data.a C = Q.V.data.a C}
  have hc : H.Countable := (J.countable_special_smooth D.smooth (J.closedTransported D.smooth)).mono
    (fun _ h => h.1)
  have hp : J.LocalHodgeRepresentation P.V :=
    (P.V.directSum_quotient_left Q.V (P.weight.trans Q.weight.symm)).representation
  have hq : J.LocalHodgeRepresentation Q.V :=
    (P.V.directSum_quotient_right Q.V (P.weight.trans Q.weight.symm)).representation
  refine ⟨H,hc,?_,fun u v he => ?_⟩
  · intro hm
    let a : D.X := ⟨x,y⟩
    have he := (hq.orbit_eq_iff_special (B:=D) a).mpr ⟨whole D.X,hm.1,mem_univ _,hm.2⟩
    obtain ⟨_,_,_,hg⟩ := hp a
    exact hn.not_ge ((hg.self.pointOrbitRank_le (A:=D)).trans_eq he)
  obtain ⟨C,hs,hm,hr⟩ := (hq.orbit_eq_iff_special (B:=D) ⟨u,v⟩).mp he
  exact mem_iUnion₂.mpr ⟨C,⟨hs,hr⟩,hm⟩

end
end ZilberPink.Coordinates.WeightedVariation
