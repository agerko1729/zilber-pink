import ZilberPink.SchneiderConclusion
import ZilberPink.PeriodSquarePullback
import ZilberPink.BBTSquareFactor

/-!
# The algebraic period model and the atypical locus for elliptic pairs
-/

namespace ZilberPink

open Set Coordinates AffineLine
noncomputable section

namespace Coordinates.Variation

variable {S : ModelObj} {r : ℕ} {V : Variation S.M r} {z : S.X}
    {Γ : Subgroup (RationalChange r)} {hΓ : V.monodromyGroup z ≤ Γ}
    {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}

theorem AlgebraicPeriodFactor.imageAtypical_finiteUnion (F : V.AlgebraicPeriodFactor S.smooth hΓ N)
    (hl : V.DomainLevel S.smooth z Γ) (h : V.FiniteOptima) : FiniteUnion F.imageAtypical := by
  rw [F.imageAtypical_eq hl,V.atypicalBySheaf_eq,V.atypicalByDimension_eq S.smooth hΓ hl]
  exact (V.chosen_of_finiteOptima S.smooth hΓ hl h).2.1.finiteUnion

end Coordinates.Variation

namespace Legendre

variable {S : ModelObj}

theorem PeriodSquare.factored_pullback {f : S.X → PeriodSquare.Plane}
    (hf : S.M.RegularInCharts PeriodSquare.M f) {z : S.X}
    {Γ : Subgroup (RationalChange 4)} {hΓ : (PeriodSquare.pair.pullback hf).monodromyGroup z ≤ Γ}
    (hl : (PeriodSquare.pair.pullback hf).DomainLevel S.smooth z Γ)
    {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}
    (F : (PeriodSquare.pair.pullback hf).AlgebraicPeriodFactor S.smooth hΓ N) :
    FiniteUnion F.imageAtypical :=
  F.imageAtypical_finiteUnion hl (PeriodSquare.finiteOptima.regular_pullback hf PeriodSquare.smooth_plane)

def Parameter.toLine {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A : Parameter M) (x : X) : Space twice := of (A.f x) (by simp [twice,A.nonzero x,A.ne_one x])

namespace ModularSquare

variable (A B : Parameter S.M) (hf : S.M.RegularInCharts PeriodSquare.L A.toLine)
    (hg : S.M.RegularInCharts PeriodSquare.L B.toLine)
include hf hg

theorem finiteOptima : (system A B).FiniteOptima :=
  (PeriodSquare.finiteOptima_parameters (hf.segreMk hg) A B (fun _ => rfl) (fun _ => rfl)).mpr
    (PeriodSquare.finiteOptima.regular_pullback (hf.segreMk hg) PeriodSquare.smooth_plane)

theorem zilberPink : Variation.PullbackZilberPink (A:=S) (system A B) :=
  (system A B).pullbackZilberPink_iff.mpr (finiteOptima A B hf hg)

variable (ha : (system A B).data.a (whole S.X) = 2) (z : S.X)

/-- At the ordered product level the two j-invariants give an actual
algebraic model. The reduced target has a dominant period map. -/
def regularFactor : (system A B).AlgebraicPeriodFactor S.smooth (monodromy_le_level A B z) Target :=
  factor A B S.smooth ha z (by
    have hh := regular_values hf hg
    exact hh)

theorem regularFactor_conclusion :
    (system A B).ArithmeticLevel S.smooth z level ∧
      DenseRange (regularFactor A B hf hg ha z).restrictToImage.f ∧
      FiniteUnion (regularFactor A B hf hg ha z).imageAtypical := by
  have hl := arithmetic_level A B S.smooth z ha
  let F := regularFactor A B hf hg ha z
  exact ⟨hl,F.dense_restrictToImage,F.imageAtypical_finiteUnion hl.domain (finiteOptima A B hf hg)⟩

end ModularSquare
end Legendre
end
end ZilberPink
