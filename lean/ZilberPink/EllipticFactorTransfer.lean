import ZilberPink.EllipticFactorExternal
import ZilberPink.ABZPowers
import ZilberPink.BFTransfer
import ZilberPink.FFShift

/-!
# Finiteness for regular families from ordinary elliptic powers
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {S : ModelObj} {I J : Type} {W V : WeightedVariation S.M 1}
    {u : S.X → I → ℂ} {v : S.X → J → ℂ}

def Parameters.reindex (P : Parameters W u) (i : J → I) (hi : Function.Surjective i)
    (he : ∀ x j, v x j = u x (i j)) : Parameters W v where
  avoids x j := by rw [he]; exact P.avoids x _
  factors x := (P.factors x).reindex i hi (by intro j; simp only [periods,he])

theorem Parameters.defect_eq [Finite J] (P : Parameters W u) (Q : Parameters V v) (i : J → I)
    (hi : Function.Surjective i) (he : ∀ x j, v x j = u x (i j)) : W.V.data.e = V.V.data.e := by
  have hr (x : S.X) : W.V.pointOrbitRank x - V.V.pointOrbitRank x = 0 := by
    rw [(P.reindex i hi he).rank,Q.rank,sub_self]
  funext Y
  change W.V.data.a Y - sdim Y = V.V.data.a Y - sdim Y
  rw [Variation.orbit_shift_of_points hr,add_zero]

/-- The source, the parameters and their joint closed inputs may be complex. -/
def RegularParametersFinite : Prop :=
  ∀ (S : ModelObj) (I : Type) [Finite I] (W : WeightedVariation S.M 1)
    (f : I → S.X → Space twice), (∀ i, S.M.RegularInCharts line.M (f i)) →
    Parameters W (values f) → W.V.FiniteOptima

variable {B : ModelObj} [Finite I] {U : WeightedVariation B.M 1} {f : I → B.X → Space twice}
    (P : Parameters U (values f)) (hB : B.M.StableOverAlgebraics)
include P hB

theorem Parameters.ordinaryPowerFinite (hf : ∀ i, B.M.RegularInCharts line.M (f i))
    (h : RegularParametersFinite) : B.OrdinaryPowerFinite U := by
  apply (B.ordinaryPowerFinite_iff_complex U hB).mpr
  intro k
  exact h (ModelObj.origin.power B k) _ _ _ (external_regular ModelObj.origin B k hf)
    (P.power ModelObj.origin B k)

theorem Parameters.regularParametersFinite [Nonempty I] {g : Space twice → B.X}
    (hg : line.M.RegularInCharts B.M g) (he : ∀ x i, f i (g x) = x)
    (h : B.OrdinaryPowerFinite U) : RegularParametersFinite := by
  classical
  intro S K _ W F hF Q
  letI := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  let G := fun j => g ∘ F (e j)
  have hG : ∀ j, S.M.RegularInCharts B.M (G j) := fun j => hg.comp (hF (e j))
  have ht := S.finiteOptima_ofFn B U G hG hB ((B.arithmeticJointFinite_iff_powers U hB).mpr h)
  let i : Fin (Fintype.card K) × I → K := fun j => e j.1
  have hi : Function.Surjective i := fun j => ⟨(e.symm j,Classical.arbitrary I),e.apply_symm_apply j⟩
  have hd := Q.defect_eq (P.pullbacks G hG) i hi (fun x j => congrArg coord (he (F (e j.1) x) j.2))
  intro A hA
  rw [hd]
  exact ht A hA

end
end ZilberPink.Legendre.Factors
