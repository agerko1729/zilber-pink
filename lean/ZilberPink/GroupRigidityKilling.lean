import ZilberPink.GroupRigidityBracket

/-! The Killing form projects a matrix coboundary to an inner Lie coboundary. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)

theorem killing_surjective : Surjective (D.E.killing ℂ) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
  exact (injective_iff_map_eq_zero _).mpr fun x h =>
    (D.nondegenerate_killing ℂ).1 x fun y => LinearMap.congr_fun h y

theorem trace_conjugate {T : Mat D.s} (hT : T ∈ D.E.bracketGroup) (A : Mat D.s) (y : Vec D.s) :
    (T * A * T⁻¹ * D.E.adjointMap ℂ (T.mulVec y)).trace = (A * D.E.adjointMap ℂ y).trace := by
  have hu := isUnit_iff_ne_zero.mpr hT.1
  rw [adjoint_conjugate _ hT]
  simp only [mul_assoc,T.nonsing_inv_mul_cancel_left _ hu]
  rw [Matrix.trace_mul_comm T,mul_assoc,mul_assoc,T.nonsing_inv_mul hu,mul_one]

theorem killing_invariant {T : Mat D.s} (hT : T ∈ D.E.bracketGroup) (x y : Vec D.s) :
    D.E.killing ℂ (T.mulVec x) (T.mulVec y) = D.E.killing ℂ x y := by
  rw [D.E.killing_apply,D.E.killing_apply,adjoint_conjugate _ hT x,trace_conjugate D hT]

theorem project_coboundary {T A : Mat D.s} (hT : T ∈ D.E.bracketGroup) {u : Vec D.s}
    (hu : D.E.adjointMap ℂ u = A - T * A * T⁻¹) :
    ∃ x, u = x - T.mulVec x := by
  let f := ((Matrix.traceLinearMap (Fin D.s) ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).comp (D.E.adjointMap ℂ)
  obtain ⟨x,hx⟩ := killing_surjective D f
  have hv (y) : D.E.killing ℂ x y = (A * D.E.adjointMap ℂ y).trace := LinearMap.congr_fun hx y
  refine ⟨x,sub_eq_zero.mp ((D.nondegenerate_killing ℂ).1 _ fun y => ?_)⟩
  have hy : T.mulVec (T⁻¹.mulVec y) = y := by rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT.1),one_mulVec]
  rw [←hy,map_sub,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,killing_invariant D hT,hv,hv,
    D.E.killing_apply,hu,sub_mul,Matrix.trace_sub,trace_conjugate D hT,sub_self]

theorem dual_fixed_zero {G : Type} (ρ : G → Mat D.s) (hρ : ∀ g, ρ g ∈ D.E.bracketGroup)
    (hk : ∀ x, (∀ g, (ρ g).mulVec x = x) → x = 0) (f : Vec D.s →ₗ[ℂ] ℂ)
    (hf : ∀ g x, f ((ρ g).mulVec x) = f x) : f = 0 := by
  obtain ⟨x,rfl⟩ := killing_surjective D f
  rw [hk x ?_,map_zero]
  intro g
  refine sub_eq_zero.mp ((D.nondegenerate_killing ℂ).1 _ fun y => ?_)
  have hy : (ρ g).mulVec ((ρ g)⁻¹.mulVec y) = y := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hρ g).1),one_mulVec]
  rw [←hy,map_sub,LinearMap.sub_apply,killing_invariant D (hρ g),hf,sub_self]

end
end ZilberPink.GroupRigidity
