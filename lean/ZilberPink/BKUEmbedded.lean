import ZilberPink.BKUImages
import ZilberPink.ConnectedEmbeddedZilberPink

/-!
# Proper maps at neat levels already test the conjecture on embedded examples
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

theorem Conjecture.points (h : Conjecture) : ConnectedEmbeddedPoints := by
  intro B W z hg F hid
  let V := W.V
  let Γ := V.connectedPrincipalGroup B.smooth z 4
  let S := V.toSheaf B.smooth
  let D := S.toStalk
  let u := S.splits_toStalk
  let v := D.exists_splitting.choose_spec
  have he : V.genericGroup z = D.atlas.genericGroup z := D.splitting_genericGroup u v z
  have he' : Γ = D.atlas.connectedPrincipalGroup B.smooth z 4 := by
    ext e
    unfold Γ
    rw [V.mem_connectedPrincipalGroup,D.atlas.mem_connectedPrincipalGroup,he]
  have hm : D.atlas.monodromyGroup z ≤ Γ := (D.splitting_monodromy u v z) ▸ hg
  obtain ⟨G,hG⟩ : ∃ G : D.atlas.AlgebraicPeriodFactor B.smooth hm B.M, G.f = F.f :=
    D.splitting_factor u v hg hm B.smooth F
  have hi : Γ ≤ D.atlas.integralIdentityGroup B.smooth z :=
    he'.symm ▸ D.atlas.connectedPrincipalGroup_le_identity B.smooth z 4
  have hf : Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0 :=
    he'.symm ▸ D.atlas.connectedPrincipalGroup_index B.smooth z 4
  have hn : NeatLevel Γ :=
    neatLevel_of_principal (.inr rfl) fun e h' => ((V.mem_connectedPrincipalGroup B.smooth z 4 e).mp h').2.2
  have heq : D.atlas.hodgePeriodMap hm B.smooth = G.embed := by
    funext x
    have ht := G.eq_map (B.M.value x)
    rw [hG,hid] at ht
    exact ht.symm
  have hp : IsProperMap (D.atlas.hodgePeriodMap hm B.smooth) := heq.symm ▸ G.closed.isProperMap
  have hc := (finiteUnion_iff_maximal B.smooth.1).mpr (h B W.r D z Γ hm hi hf hn hp)
  have hl := (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf).domain
  rw [atypical_eq D.atlas hm B.smooth hl hp,Variation.atypicalBySheaf_eq,
    D.atlas.atypicalByDimension_eq B.smooth hm hl] at hc
  have hz := D.atlas.nondense_of_combined hm hl hc
  have ht : V.data.numerical = D.atlas.data.numerical := D.splitting_numerical u v B.smooth
  exact (V.openOrbitBound_of_numerical_nondense B.smooth (ht.symm ▸ hz)).points

end
end ZilberPink.Coordinates.BKU
