import ZilberPink.StalkSplittingFactor
import ZilberPink.AlgebraicZilberPink

/-!
# Numerical non-density for closed period embeddings in weight one
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Only the numerical family is tested, on integral weight-one systems
whose period map at the indicated level is itself a closed embedding
with the two local holomorphic extension properties. -/
def EmbeddedWeightOneNonDensity : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r), D.weight = 1 →
    ∀ (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ),
      D.atlas.ArithmeticLevel B.smooth z Γ →
      ∀ F : D.atlas.AlgebraicPeriodFactor B.smooth hg B.M, F.f = id →
        closure (locus D.atlas.data.numerical) ≠ univ

variable (B : ModelObj) {r : ℕ} (V : Variation B.M r) {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.ArithmeticLevel B.smooth z Γ)
    {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}

include hl in
theorem Variation.exists_stalkFactor (F : V.AlgebraicPeriodFactor B.smooth hg N) :
    ∃ (D : StalkVariation B.M r) (hk : D.atlas.monodromyGroup z ≤ Γ)
      (G : D.atlas.AlgebraicPeriodFactor B.smooth hk N), D.weight = V.weight ∧
      D.atlas.ArithmeticLevel B.smooth z Γ ∧ G.f = F.f ∧
      D.atlas.data.numerical = V.data.numerical ∧ D.atlas.atypicalByDimension hk = V.atypicalByDimension hg := by
  let W := V.toSheaf B.smooth
  let D := W.toStalk
  let h := W.splits_toStalk
  let k := D.exists_splitting.choose_spec
  have hk : D.atlas.monodromyGroup z ≤ Γ := (D.splitting_monodromy h k z) ▸ hg
  have hL := (D.splitting_level h k B.smooth z Γ).mp hl
  obtain ⟨G,hG⟩ := D.splitting_factor h k hg hk B.smooth F
  exact ⟨D,hk,G,rfl,hL,hG,D.splitting_numerical k h B.smooth,D.splitting_atypical k h hk hg B.smooth hL.domain⟩

variable {B V hg hl}

theorem FactoredZilberPink.variation (h : FactoredZilberPink) (B : ModelObj) (V : Variation B.M r)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel B.smooth z Γ) [IrreducibleSpace T]
    (F : V.AlgebraicPeriodFactor B.smooth hg N) (hd : DenseRange F.f) : FiniteUnion (V.atypicalByDimension hg) := by
  obtain ⟨D,hk,G,_,hL,hG,_,he⟩ := V.exists_stalkFactor B hg hl F
  have hd' : DenseRange G.f := hG.symm ▸ hd
  rw [← he,← D.atlas.atypicalBySheaf_eq B.smooth hk hL.domain,G.atypical_eq hL.domain hd']
  exact h B r D z Γ hk hL T m N G hd'

theorem FactoredZilberPink.embedded (h : FactoredZilberPink) : EmbeddedWeightOneNonDensity := by
  intro B r D _ z Γ hg hl F hid
  have hd : DenseRange F.f := by rw [hid]; exact surjective_id.denseRange
  apply D.atlas.nondense_of_combined hg hl.domain
  rw [← D.atlas.atypicalByDimension_eq B.smooth hg hl.domain]
  exact h.variation B D.atlas hg hl F hd

theorem EmbeddedWeightOneNonDensity.variation (h : EmbeddedWeightOneNonDensity) (B : ModelObj)
    (V : Variation B.M r) (hw : V.weight = 1) {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.ArithmeticLevel B.smooth z Γ)
    (F : V.AlgebraicPeriodFactor B.smooth hg B.M) (hid : F.f = id) : closure (locus V.data.numerical) ≠ univ := by
  obtain ⟨D,hk,G,hw',hL,hG,he,_⟩ := V.exists_stalkFactor B hg hl F
  rw [← he]
  exact h B r D (hw'.trans hw) z Γ hk hL G (hG.trans hid)

end
end ZilberPink.Coordinates
