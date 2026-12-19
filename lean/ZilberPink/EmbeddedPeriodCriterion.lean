import ZilberPink.EmbeddedWeightOne
import ZilberPink.OrbitBoundDominance

/-!
# Testing the orbit bound using a closed period embedding
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace Variation.AlgebraicPeriodFactor

variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {Γ : Subgroup (RationalChange r)}
    {hg : V.monodromyGroup z ≤ Γ}

theorem atypical_of_smooth_target (F : V.AlgebraicPeriodFactor A.smooth hg B.M)
    (hl : V.DomainLevel A.smooth z Γ) (hd : DenseRange F.f) :
    V.atypicalByDimension hg = V.data.numerical := by
  rw [← V.atypicalBySheaf_eq A.smooth hg hl,F.atypical_eq hl hd]
  ext Y
  simp only [Variation.algebraicAtypical,mem_setOf_eq,V.pathSpecial_eq_smooth A.smooth,
    ← F.regular.imageClosure_whole hd,← F.period_dimension hl]
  refine and_congr_right fun _ => ⟨fun h => h.resolve_right ?_,Or.inl⟩
  intro h
  obtain ⟨x,hx⟩ := (F.regular.imageClosure Y).isIrreducible.1
  obtain ⟨j,hj⟩ : ∃ j, B.M.rep x j ≠ 0 := by
    by_contra! hn
    exact B.M.nonzero x (funext hn)
  have hm := (B.M.mem_coordinateSingular_iff_not_regularLocalRing hj).mpr (h x hx j hj)
  rw [B.M.coordinateSingular_eq_empty B.smooth] at hm
  exact hm

theorem period_of_identity (F : V.AlgebraicPeriodFactor A.smooth hg A.M)
    (hl : V.DomainLevel A.smooth z Γ) (hid : F.f = id) (Y : Subvariety A.X) :
    V.data.p Y = sdim Y := by
  have he : F.regular.imageClosure Y = Y := by
    apply SetLike.coe_injective
    change closure (F.f '' (Y : Set A.X)) = (Y : Set A.X)
    rw [hid,image_id,Y.isClosed.closure_eq]
  rw [F.period_dimension hl Y,he]

end Variation.AlgebraicPeriodFactor

theorem embeddedWeightOneNonDensity_iff_bound : EmbeddedWeightOneNonDensity ↔
    ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), V.weight = 1 →
      ∀ (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel B.smooth z Γ →
        ∀ F : V.AlgebraicPeriodFactor B.smooth hg B.M, F.f = id → V.OpenOrbitBound := by
  refine ⟨fun h B _ V hw _ _ hg hl F hid =>
    Variation.openOrbitBound_of_numerical_nondense B.smooth (h.variation B V hw hg hl F hid),?_⟩
  intro h B r D hw z Γ hg hl F hid
  exact (h B r D.atlas hw z Γ hg hl F hid).nondense (F.period_of_identity hl.domain hid _)

theorem EmbeddedWeightOneNonDensity.bound_of_dominant (h : EmbeddedWeightOneNonDensity)
    {A B : ModelObj} {r s : ℕ} {f : A.X → B.X} (V : Variation B.M r)
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f) (W : Variation A.M s) (hw : W.weight = 1)
    (hq : W.LocalHodgeRepresentation (V.pullback hf)) {z : A.X} {Γ : Subgroup (RationalChange s)}
    (hg : W.monodromyGroup z ≤ Γ) (hl : W.ArithmeticLevel A.smooth z Γ)
    (F : W.AlgebraicPeriodFactor A.smooth hg A.M) (hid : F.f = id) : V.OpenOrbitBound := by
  apply (V.openOrbitBound_iff_pullback hf hd).mpr
  exact (embeddedWeightOneNonDensity_iff_bound.mp h A s W hw z Γ hg hl F hid).representation A.smooth hq

end
end ZilberPink.Coordinates
