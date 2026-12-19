import ZilberPink.EmbeddedPointBound

/-!
# The affine point test on integral local systems
-/

namespace ZilberPink.Coordinates

open AffinePrincipal
noncomputable section

/-- The level is specified by equality so that it can be held
fixed during a change of splitting. -/
def StalkEmbeddedPointBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := obj p hp
    ∀ (r : ℕ) (D : StalkVariation B.M r), D.weight = 1 →
      ∀ (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ),
        Γ = D.atlas.monodromyGroup z ⊔ D.atlas.integralDomainGroup B.smooth z →
        ∀ F : D.atlas.AlgebraicPeriodFactor B.smooth hg B.M, F.f = id → D.atlas.OpenPointBound

theorem stalkEmbeddedPointBound_iff : StalkEmbeddedPointBound ↔ EmbeddedPointBound := by
  constructor
  · intro hb d p hp B W z Γ F hid
    let L := W.V.toSheaf B.smooth
    let D := L.toStalk
    let h := L.splits_toStalk
    let k := D.exists_splitting.choose_spec
    have he : Γ = D.atlas.monodromyGroup z ⊔ D.atlas.integralDomainGroup B.smooth z := by
      change (D.system h).monodromyGroup z ⊔ (D.system h).integralDomainGroup B.smooth z =
        (D.system k).monodromyGroup z ⊔ (D.system k).integralDomainGroup B.smooth z
      rw [D.splitting_monodromy h k,Variation.integralDomainGroup,Variation.integralDomainGroup,
        D.splitting_integral h k,D.splitting_stabilizer h k]
    have hk : D.atlas.monodromyGroup z ≤ Γ := he.symm ▸ le_sup_left
    have hh : (D.system h).monodromyGroup z ≤ Γ := le_sup_left
    obtain ⟨G,hG⟩ := D.splitting_factor h k hh hk B.smooth F
    exact (hb d p hp _ D W.weight z Γ hk he G (hG.trans hid)).orbit (congrFun (D.splitting_orbit k h))
  intro hb d p hp B r D hw z Γ hg he F hid
  subst Γ
  exact hb d p hp ⟨r,D.atlas,hw⟩ z F hid

end
end ZilberPink.Coordinates
