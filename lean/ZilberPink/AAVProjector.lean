import ZilberPink.AAVNormalize
import ZilberPink.AAVSection
import ZilberPink.AAEResidual

/-!
# A moderate projection onto the tangent of the affine sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial
open scoped Topology

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n} (N : MaximalSystem L u x)

theorem exists_tangent_projection (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) :
    ∃ P : ℕ → Vec n →L[ℂ] Vec n, ModerateNorm L u g P ∧
      ∀ a, (∀ v, P a v ∈ N.tangentSpace a) ∧ (∀ v ∈ N.tangentSpace a, P a v = v) := by
  let S := free N.s
  let Q := LinearMap.toContinuousLinearMap (S.subtype.comp S.subtype.leftInverse)
  have hq (x) : Q x ∈ S := (S.subtype.leftInverse x).property
  have he (x) (h : x ∈ S) : Q x = x :=
    congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj S.ker_subtype ⟨x,h⟩)
  let A := fun a => atPoint (N.p a) (x a)
  let P := fun a => (asOperator (A a)⁻¹).comp (Q.comp (asOperator (A a)))
  have ha : ModerateNorm L u g (fun a => asOperator (A a)) :=
    moderateNorm_asOperator hu (fun i j => ((N.low_jac hu.2).entry i j).moderate_eval hu hm)
  have hb : ModerateNorm L u g (fun a => asOperator (A a)⁻¹) :=
    moderateNorm_asOperator hu (N.moderate_inverse_jac hu hm (fun _ => by simpa using negligible_zero L u g) hg)
  refine ⟨P,hb.comp hu ((ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := Q))).comp hu ha),fun a => ?_⟩
  have hi := isUnit_iff_ne_zero.mpr (N.det a)
  constructor
  · intro v
    change (A a).mulVec ((A a)⁻¹.mulVec (Q ((A a).mulVec v))) ∈ S
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hi,Matrix.one_mulVec]
    exact hq _
  intro v hv
  change (A a)⁻¹.mulVec (Q ((A a).mulVec v)) = v
  rw [he ((A a).mulVec v) hv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,Matrix.one_mulVec]

end ZilberPink.Precision.Locus.MaximalSystem
