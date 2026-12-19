import ZilberPink.MAInvariant
import ZilberPink.EARecover
import ZilberPink.TSRestriction

/-!
# The adjoint action in coordinates on a subsystem

Restrict conjugation to a rational matrix space using an
integral inclusion and a left inverse. The differential
is the restriction of the bracket when the space is
invariant.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Set EndHodge
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ} (E : IntegralEmbedding (r * r) s)

def coordinates : MTQuotient (r * r) s :=
  ⟨E.L, E.A, E.LA, fun σ => by ext; simp [L], E.rational_A⟩

noncomputable def Ad (A : Mat r) : Mat s := E.coordinates.l (action A)

noncomputable def ad : Mat r →ₗ[ℂ] Mat s :=
  E.coordinates.l.comp (fderiv ℂ action 1).toLinearMap

theorem Ad_apply (A : Mat r) : E.Ad A = E.L * action A * E.A := rfl

theorem ad_apply (X : Mat r) : E.ad X = E.L * EndHodge.ad X * E.A := by
  change E.L * fderiv ℂ action 1 X * E.A = _
  rw [fderiv_action_apply]

theorem fderiv_Ad : (fderiv ℂ E.Ad 1).toLinearMap = E.ad := by
  have h := (analytic_action_at (B := (1 : Mat r)) (by simp)).differentiableAt.hasFDerivAt
  have he := (E.coordinates.l.toContinuousLinearMap.hasFDerivAt.comp 1 h).fderiv
  exact congrArg ContinuousLinearMap.toLinearMap he

variable {E} {U : Submodule ℂ (Mat r)} (hE : E.space = subspace U)
include hE

theorem regularHom_Ad {G : Set (Mat r)} (hG : RationalGroup G) (h : G ⊆ normalizer U) :
    RegularHom G E.Ad := by
  apply E.coordinates.regularHom_restriction (EndHodge.regularHom hG)
  intro A ha
  change action A * E.A = E.A * (E.L * action A * E.A)
  symm
  apply E.induce
  rw [hE]
  intro v hv
  change unpack ((pair A A⁻¹).mulVec v) ∈ U
  rw [unpack_mulVec]
  exact (h ha).2 _ hv

theorem ad_mulVec {X : Mat r} (h : ∀ T ∈ U, X * T - T * X ∈ U) (v : Vec s) :
    unpack (E.A.mulVec ((E.ad X).mulVec v)) =
      X * unpack (E.A.mulVec v) - unpack (E.A.mulVec v) * X := by
  let T := unpack (E.A.mulVec v)
  have hp : pack T = E.A.mulVec v := pack_unpack _
  have hv : T ∈ U := (mem_subspace.mp (hE ▸ E.mem_space v))
  have ht : pack (X * T - T * X) ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact h T hv
  rw [ad_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hp, ad_mulVec_pack, E.project ht,
    unpack_pack, unpack_pack]

theorem ad_eq_zero_of_commute {X : Mat r} (h : ∀ T ∈ U, Commute X T) : E.ad X = 0 := by
  have he (T : Mat r) (ht : T ∈ U) : X * T - T * X = 0 := sub_eq_zero.mpr (h T ht).eq
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply E.injective
  apply (unpackEquiv r).injective
  change unpack (E.A.mulVec ((E.ad X).mulVec v)) = unpack (E.A.mulVec ((0 : Mat s).mulVec v))
  rw [ad_mulVec hE (fun T ht => by rw [he T ht]; exact U.zero_mem), Matrix.zero_mulVec, Matrix.mulVec_zero]
  exact he _ (mem_subspace.mp (hE ▸ E.mem_space v))

theorem commute_of_ad_eq_zero {X : Mat r} (h : ∀ T ∈ U, X * T - T * X ∈ U) (hz : E.ad X = 0)
    {T : Mat r} (hT : T ∈ U) : Commute X T := by
  have hp : pack T ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact hT
  have he := ad_mulVec hE h (E.L.mulVec (pack T))
  rw [hz, Matrix.zero_mulVec, Matrix.mulVec_zero, E.project hp, unpack_pack] at he
  exact sub_eq_zero.mp he.symm

end ZilberPink.Coordinates.IntegralEmbedding
