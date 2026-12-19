import ZilberPink.StalkSplittingLocus
import ZilberPink.IntegralLocalSystem

/-!
# The integral sheaf version of Hodge-theoretic Zilber–Pink
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace StalkVariation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (D : StalkVariation M r)

theorem localSystem : LatticeSheaf.LocalSystem D.lattice.presheaf r :=
  D.frames.localSystem

/-- Choose a polarized splitting in each marked fiber. The filtration
is intrinsic. At every domain level the entire family of atypical
subvarieties is independent of these choices by `splitting_atypical`. -/
def atlas : Variation M r := D.system D.exists_splitting.choose_spec

end StalkVariation

/-- Finite union for a polarizable pure integral variation on a smooth
irreducible quasi-projective coordinate model. The choice of arithmetic
level is quantified. The combined test includes singular images. -/
def IntegralZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hΓ : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
      FiniteUnion (D.atlas.atypicalByDimension hΓ)

theorem integralZilberPink_iff_stalk : IntegralZilberPink ↔ StalkZilberPinkConjecture := by
  constructor
  · intro h B r D H hs V z Γ hg hl
    let ha := D.exists_splitting.choose_spec
    have hΓ : D.atlas.monodromyGroup z ≤ Γ := (D.splitting_monodromy ha hs z).symm ▸ hg
    have hh := h B r D z Γ hΓ ((D.splitting_level hs ha B.smooth z Γ).mp hl)
    exact (D.splitting_atypical hs ha hg hΓ B.smooth hl.domain).symm ▸ hh
  · exact fun h B r D => h B r D _ D.exists_splitting.choose_spec

theorem integralZilberPink_iff_moving : IntegralZilberPink ↔ MovingGenericBound :=
  integralZilberPink_iff_stalk.trans stalkZilberPink_iff_moving

/-- The realization and quantitative estimates are mathematical
premises. The unrestricted conclusion is open. -/
theorem integralZilberPink_of_jets (h : MovingJetTests) : IntegralZilberPink :=
  integralZilberPink_iff_stalk.mpr (stalkZilberPink_of_jets h)

theorem integralZilberPink_small_or_full (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ)
    (h : r ≤ 3 ∨ D.atlas.data.p (whole B.X) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1 ∨
      D.atlas.data.p (whole B.X) = D.atlas.data.a (whole B.X)) :
    FiniteUnion (D.atlas.atypicalByDimension hΓ) :=
  D.atlas.zilberPink_small_or_full B.smooth hΓ hl h
end
end ZilberPink.Coordinates
