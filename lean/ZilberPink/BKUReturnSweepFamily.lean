import ZilberPink.BKUReturnAdjoin
import ZilberPink.CMSweepLegendre
import ZilberPink.EllipticFactorLine

/-!
# Adjoining an elliptic system in weight zero

The dimension induction needs equivariant pullbacks and the
ability to prepend a pulled-back elliptic endomorphism system.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation AffinePrincipal Legendre Legendre.Factors MovingField
noncomputable section

def ellipticEnd : WeightedVariation line.M 0 := adjoint standard

theorem elliptic_origin : Origin stable_line ellipticEnd := by
  apply Origin.adjoint
  apply Origin.self
  exact ⟨usual_domain.trans_le usual_period.ge,usual_domain.le⟩

private theorem usual_eq_parameter : usual = PeriodSquare.parameter line.M.regular_id := by
  have he (U V : Parameter line.M) (h : U.f = V.f) : U = V := by
    cases U; cases V; cases h; rfl
  apply he
  exact funext fun _ => sub_zero _

theorem letter_eq_pull {n : ℕ} (b : ℕ) (h : Amplify.cut b n ≠ 0) (i : Fin n) :
    CMSweep.letter b h i = pullback (Amplify.regular b h i) standard := by
  rw [standard,usual_eq_parameter]
  rfl

structure SweepFamily where
  accepts : {A : ModelObj} → A.M.StableOverAlgebraics → WeightedVariation A.M 0 → Prop
  pull : ∀ {A B : ModelObj} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f),
    (∀ σ x, f (ha.act σ x) = hb.act σ (f x)) → ∀ W, accepts hb W → accepts ha (pullback hf W)
  prepend : ∀ {A : ModelObj} (ha : A.M.StableOverAlgebraics)
    {f : A.X → line.X} (hf : A.M.RegularInCharts line.M f),
    (∀ σ x, f (ha.act σ x) = stable_line.act σ (f x)) → ∀ W, accepts ha W → accepts ha ((pullback hf ellipticEnd).plus W)

def origins : SweepFamily where
  accepts hb W := ∃ L, (∀ U ∈ L, Origin hb U) ∧ W = sum L
  pull ha hb _ hf he W hW := by
    obtain ⟨L,hL,rfl⟩ := hW
    refine ⟨L.map (pullback hf),?_,pullback_sum ..⟩
    rintro U hU
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hU
    exact (hL T hT).pull hf he
  prepend ha _ hf he W hW := by
    obtain ⟨L,hL,rfl⟩ := hW
    refine ⟨pullback hf ellipticEnd :: L,?_,rfl⟩
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact elliptic_origin.pull hf he
    exact hL U hU

end
end ZilberPink.Coordinates.RankOneProducts
