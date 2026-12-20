import ZilberPink.RestrictedLevelDominant
import ZilberPink.RestrictedLevelZilberPink

/-!
# Finiteness at finite-index neat levels in the connected generic group

The period quotient uses the given subgroup at every occurrence.
The comparison of universal assertions proceeds by numerical
non-density on a dominant model, without changing any singularity test.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

/-- Neat subgroups of the integral generic group, contained in the
real identity component and of finite index in all integral points. -/
def ConnectedLevelZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hi : Γ ≤ D.atlas.integralIdentityGroup B.smooth z)
    (hf : Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0), NeatLevel Γ →
      FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf).domain)

/-- Only the connected principal level l in weight one. -/
def ConnectedWeightOneZilberPink (l : ℕ) [NeZero l] : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r), D.weight = 1 →
    ∀ (z : B.X) (hg : D.atlas.monodromyGroup z ≤ D.atlas.connectedPrincipalGroup B.smooth z l),
      FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg (D.atlas.arithmeticLevel_connectedPrincipal B.smooth z l).domain)

variable {l : ℕ} [NeZero l]

theorem ConnectedWeightOneZilberPink.orbit (h : ConnectedWeightOneZilberPink l)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) (hw : V.weight = 1) : V.OpenOrbitBound := by
  obtain ⟨A,f,hf,hd,hp⟩ := V.exists_dominant_connectedLevel B.smooth l
  apply (V.openOrbitBound_iff_pullback hf hd).mpr
  let W := V.pullback hf
  let T := W.toSheaf A.smooth
  let D := T.toStalk
  let u := T.splits_toStalk
  let v := D.exists_splitting.choose_spec
  let z := Classical.arbitrary A.X
  have he : W.monodromyGroup z = D.atlas.monodromyGroup z := D.splitting_monodromy u v z
  have he' : W.genericGroup z = D.atlas.genericGroup z := D.splitting_genericGroup u v z
  have hg : D.atlas.monodromyGroup z ≤ D.atlas.connectedPrincipalGroup A.smooth z l := by
    intro e hmem
    rw [D.atlas.mem_connectedPrincipalGroup,← he',← W.mem_connectedPrincipalGroup A.smooth z l e]
    exact hp z (he.symm ▸ hmem)
  have ha := (D.atlas.arithmeticLevel_connectedPrincipal A.smooth z l).domain
  have hc := h A r D hw z hg
  rw [Variation.atypicalBySheaf_eq,D.atlas.atypicalByDimension_eq A.smooth hg ha] at hc
  have hn := D.atlas.nondense_of_combined hg ha hc
  have heq : W.data.numerical = D.atlas.data.numerical := D.splitting_numerical u v A.smooth
  exact W.openOrbitBound_of_numerical_nondense A.smooth (heq.symm ▸ hn)

theorem analyticZilberPink_iff_connectedWeightOne :
    AnalyticZilberPink ↔ ConnectedWeightOneZilberPink l := by
  constructor
  · intro h B r D _ z hg
    exact h B r D z _ hg (D.atlas.arithmeticLevel_connectedPrincipal B.smooth z l)
  intro h
  apply WeightOnePointBound.analytic
  intro d p hp W
  exact (h.orbit (AffinePrincipal.obj p hp) W.V W.weight).points

theorem analyticZilberPink_iff_connectedLevel : AnalyticZilberPink ↔ ConnectedLevelZilberPink := by
  refine ⟨fun h B r D z Γ hg hi hf _ =>
    h B r D z Γ hg (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf),fun h => ?_⟩
  apply (analyticZilberPink_iff_connectedWeightOne (l := 3)).mpr
  intro B r D _ z hg
  refine h B r D z _ hg
    (D.atlas.connectedPrincipalGroup_le_identity B.smooth z 3)
    (D.atlas.connectedPrincipalGroup_index B.smooth z 3) ?_
  exact neatLevel_of_principal (.inl rfl) fun e he => ((D.atlas.mem_connectedPrincipalGroup B.smooth z 3 e).mp he).2.2

end
end ZilberPink.Coordinates
