import ZilberPink.RestrictedLevelDomain
import ZilberPink.EmbeddedZilberPink
import ZilberPink.OrbitBoundDominance

/-!
# Testing universal finiteness at one principal level

Only weight one and the principal congruence subgroup in the integral
domain group are tested. A system contributes a test only if this
subgroup contains its monodromy.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

def PrincipalWeightOneZilberPink (l : ℕ) [NeZero l] : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r), D.weight = 1 →
    ∀ (z : B.X) (hg : D.atlas.monodromyGroup z ≤ D.atlas.principalDomainGroup B.smooth z l),
      FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg (D.atlas.arithmeticLevel_principal B.smooth z l).domain)

variable {l : ℕ} [NeZero l]

theorem PrincipalWeightOneZilberPink.orbit (h : PrincipalWeightOneZilberPink l) (hl : l = 3 ∨ l = 4)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) (hw : V.weight = 1) : V.OpenOrbitBound := by
  obtain ⟨A,f,hf,hd,hp⟩ := V.exists_principal_dominant B.smooth l
  apply (V.openOrbitBound_iff_pullback hf hd).mpr
  let W := V.pullback hf
  let T := W.toSheaf A.smooth
  let D := T.toStalk
  let u := T.splits_toStalk
  let v := D.exists_splitting.choose_spec
  let z := Classical.arbitrary A.X
  have he : W.monodromyGroup z = D.atlas.monodromyGroup z := D.splitting_monodromy u v z
  have hg := D.atlas.monodromy_le_principal A.smooth z l hl (he ▸ hp z)
  have ha := (D.atlas.arithmeticLevel_principal A.smooth z l).domain
  have hc := h A r D hw z hg
  rw [Variation.atypicalBySheaf_eq,D.atlas.atypicalByDimension_eq A.smooth hg ha] at hc
  have hn := D.atlas.nondense_of_combined hg ha hc
  have he' : W.data.numerical = D.atlas.data.numerical := D.splitting_numerical u v A.smooth
  exact W.openOrbitBound_of_numerical_nondense A.smooth (he'.symm ▸ hn)

/-- Finiteness is tested universally. Singular loci at the two levels
need not correspond under the change of base or level. -/
theorem analyticZilberPink_iff_principalWeightOne (hl : l = 3 ∨ l = 4) :
    AnalyticZilberPink ↔ PrincipalWeightOneZilberPink l := by
  constructor
  · intro h B r D _ z hg
    exact h B r D z _ hg (D.atlas.arithmeticLevel_principal B.smooth z l)
  intro h
  apply WeightOnePointBound.analytic
  intro d p hp W
  exact (h.orbit hl (AffinePrincipal.obj p hp) W.V W.weight).points

end
end ZilberPink.Coordinates
