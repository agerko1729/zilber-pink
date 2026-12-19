import ZilberPink.ABFBox
import ZilberPink.ABFProjection

/-!
# Polynomials restricted to a group

This image is the quotient of the polynomials of bounded
degree by those vanishing on the group. We use the lower
bound from a box instead of the sharper binomial bound in
OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*,
in the discussion of mean jet order.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

variable {r : ℕ} (G : Set (Mat r))

def evaluateOn : MvPolynomial (Fin (r*r)) ℂ →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun T : G => (aeval (EndHodge.pack T.val)).toLinearMap

theorem evaluateOn_apply (p) (T : G) : evaluateOn G p T = eval (EndHodge.pack T.val) p := rfl

def groupPolynomials (d : ℕ) : Submodule ℂ (G → ℂ) :=
  (restrictTotalDegree (Fin (r*r)) ℂ d).map (evaluateOn G)

instance groupPolynomials_finite (d : ℕ) : FiniteDimensional ℂ (groupPolynomials G d) := by
  unfold groupPolynomials
  infer_instance

theorem exists_polynomial {d : ℕ} (p : groupPolynomials G d) :
    ∃ q : MvPolynomial (Fin (r*r)) ℂ, q.totalDegree ≤ d ∧ ∀ T : G, eval (EndHodge.pack T.val) q = p.val T := by
  obtain ⟨q,hq,he⟩ := p.property
  exact ⟨q,(mem_restrictTotalDegree _ _ _).mp hq,fun T => congrFun he T⟩

theorem box_le_finrank_groupPolynomials {G : Set (Mat r)} (hG : RationalGroup G) (d : ℕ) :
    let h := finrank ℂ (lieSpace hG)
    d^h ≤ finrank ℂ (groupPolynomials G (h*d)) := by
  let h := finrank ℂ (lieSpace hG)
  let U := restrictTotalDegree (Fin h) ℂ (h*d)
  obtain ⟨i,hi⟩ := exists_free_entries hG
  let L := (evaluateOn G).comp ((rename i).toLinearMap.comp U.subtype)
  have hL (p : U) : L p ∈ groupPolynomials G (h*d) :=
    ⟨_,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_rename_le i _).trans ((mem_restrictTotalDegree _ _ _).mp p.property)),rfl⟩
  let Q := L.codRestrict (groupPolynomials G (h*d)) hL
  have hj : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique fun p hp => Subtype.ext (hi p.val (fun T hT => ?_))
    have he := congrFun (congrArg Subtype.val (show Q p = 0 from hp)) ⟨T,hT⟩
    change eval (EndHodge.pack T) (rename i p.val) = 0 at he
    rwa [eval_rename] at he
  exact (box_le_finrank_totalDegree h d).trans (LinearMap.finrank_le_finrank_of_injective (f := Q) hj)

end
end ZilberPink.Coordinates.Jets
