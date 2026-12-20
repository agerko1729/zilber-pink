import ZilberPink.PhysicalIndexKernel
import ZilberPink.ScottMatrices

/-!
# The residue cost as a sum of local codimensions
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Module Coordinates PlaneFlag
noncomputable section

variable {P : Finset ℂ} {r : ℕ}

theorem commutator_dimension (A B : Edge P r) :
    finrank ℂ (commutator A B).range = ∑ t, finrank ℂ (Scott.commutator (B t) (A t)).range := by
  classical
  let R := commutator A B
  let S := fun t => Scott.commutator (B t) (A t)
  have he (X : Edge P r) (t) : R X t = S t (-X t) := by
    change X t * A t - B t * X t = B t * (-X t) - (-X t) * A t
    rw [mul_neg,neg_mul,neg_sub_neg]
  let F : R.range →ₗ[ℂ] (∀ t, (S t).range) :=
    LinearMap.pi fun t => ((LinearMap.proj t).comp R.range.subtype).codRestrict (S t).range
      (fun y => by
        obtain ⟨X,hX⟩ := y.property
        exact ⟨_,(he X t).symm.trans (congrFun hX t)⟩)
  have hi : Function.Injective F := fun x y h => Subtype.ext (funext fun t =>
    congrArg Subtype.val (congrFun h t))
  have hs : Function.Surjective F := by
    intro y
    choose u hu using fun t => (y t).property
    refine ⟨⟨R (-u),⟨-u,rfl⟩⟩,funext fun t => Subtype.ext ?_⟩
    change R (-u) t = (y t).val
    rw [he,Pi.neg_apply,neg_neg,hu]
  exact (LinearEquiv.ofBijective F ⟨hi,hs⟩).finrank_eq.trans (finrank_pi_fintype ℂ)

theorem cost_eq_sum (d : Fin r → ℤ) (N : PolMat r) :
    cost P d N N = ∑ t, Scott.codim (residues P d N t) := commutator_dimension _ _

end
end ZilberPink.Fuchsian.Physical
