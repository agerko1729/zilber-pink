import ZilberPink.ComparisonAdjointSystems
import ZilberPink.ComparisonAdjointGeneric

/-!
# Representations at a nonmeagre set of fibers

A possibly different rational group representation at
each of these points suffices for a linear Hodge quotient
between the two generic adjoints.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {S : ModelObj} {r s t k l : ℕ} {V : Variation S.M r} {W : Variation S.M s} {U : Variation S.M t}

def RepresentsAt (V : Variation S.M r) (W : Variation S.M s) (x : S.X) : Prop :=
  ∃ φ, V.ChartRepresentation W x x φ x

theorem LocalHodgeRepresentation.representsAt (h : V.LocalHodgeRepresentation W) (x : S.X) : V.RepresentsAt W x := by
  obtain ⟨f,hf⟩ := h.preferred x
  exact ⟨f,hf.self⟩

theorem RepresentsAt.trans {x : S.X} (h : V.RepresentsAt W x) (g : W.RepresentsAt U x) : V.RepresentsAt U x := by
  obtain ⟨φ,hi,hj,hf,he⟩ := h
  obtain ⟨ψ,_,hl,hg,he'⟩ := g
  obtain ⟨F,hF⟩ := RegularHom.exists_composite hf.regular hg.regular
  have hB := (V.polarized x x hi).basis
  have hm := hf.maps_pointGroup hB (W.polarized x x hj).basis he
  obtain ⟨hr,ht⟩ := hF (V.markedGroup_rational hi) hf hg hm
  refine ⟨F,hi,hl,hr,fun z hz => ?_⟩
  rw [ht (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB hz)), Function.comp_apply, he z hz, he' z hz]

variable {z : S.X} {E : IntegralEmbedding (r*r) k} {F : IntegralEmbedding (s*s) l}

theorem adjoint_quotient_of_nonmeagre (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (A : (V.based S.smooth z).endomorphisms.Subsystem E) (B : (W.based S.smooth z).endomorphisms.Subsystem F)
    (ha : E.space = lieSubspace (V.rational_genericGroup S.smooth z))
    (hb : F.space = lieSubspace (W.rational_genericGroup S.smooth z)) :
    A.variation.LocalHodgeQuotient B.variation := by
  let C := V.based S.smooth z
  let D := W.based S.smooth z
  let L := A.variation.directSum B.variation rfl
  have hm := C.meagre_nonmaximal.union (D.meagre_nonmaximal.union L.meagre_nonmaximal)
  obtain ⟨x,hx,hc,hd,hL⟩ : ∃ x, V.RepresentsAt W x ∧ C.dimPointLie x = C.data.g (whole S.X) ∧
      D.dimPointLie x = D.data.g (whole S.X) ∧ L.dimPointLie x = L.data.g (whole S.X) := by
    by_contra! hu
    apply h
    refine hm.mono fun y hy => ?_
    by_cases hh : C.dimPointLie (S.M.value y) = C.data.g (whole S.X)
    · by_cases hk : D.dimPointLie (S.M.value y) = D.data.g (whole S.X)
      · exact Or.inr (Or.inr (hu _ hy hh hk))
      exact Or.inr (Or.inl hk)
    exact Or.inl hh
  have hv : C.LocalHodgeRepresentation V := ((V.originalLattice z).localQuotients S.smooth).2.representation
  have hw : W.LocalHodgeRepresentation D := (W.quotient_based S.smooth z).representation
  obtain ⟨φ,hi,hj,hr,ht⟩ := ((hv.representsAt x).trans hx).trans (hw.representsAt x)
  have he := hr.map_lieSpace (C.polarized _ _ hi).basis (D.polarized _ _ hj).basis ht
  let H := V.rational_genericGroup S.smooth z
  let J := lieSpace H
  have hec : C.markedGroup x x = V.genericGroup z :=
    (C.genericGroup_eq_of_max S.smooth hc).symm.trans (V.based_genericGroup_at S.smooth z x)
  have hed : D.markedGroup x x = W.genericGroup z :=
    (D.genericGroup_eq_of_max S.smooth hd).symm.trans (W.based_genericGroup_at S.smooth z x)
  change (lieSpace (C.markedGroup_rational hi)).map _ = lieSpace (D.markedGroup_rational hj) at he
  have he' : J.map (fderiv ℂ φ 1).toLinearMap = lieSpace (W.rational_genericGroup S.smooth z) := by
    simpa only [hec,hed] using he
  rw [hec] at hr
  obtain ⟨P,hP⟩ := E.exists_adjoint_quotient F (J:=J) ha (fderiv ℂ φ 1).toLinearMap
    (fun σ _ hX => hr.derivative_map H σ hX) (by rw [he']; exact hb)
  apply LocalHodgeQuotient.of_joint_max S.smooth rfl hL (P:=P)
  intro a ha'
  let T := torusOperator C.weight C.label (C.H x x) a
  have ht' : T ∈ V.genericGroup z := V.based_torus_mem S.smooth z hi ha'
  have hk := hP T (φ T) (fun _ hu => hr.conjugate_derivative H ht' hu)
  unfold T at hk
  rw [ht a ha',A.Ad_torus hi ha',B.Ad_torus hj ha'] at hk
  exact hk

end
end ZilberPink.Coordinates.Variation
