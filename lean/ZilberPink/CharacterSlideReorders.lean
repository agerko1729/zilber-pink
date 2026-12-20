import ZilberPink.MeridianOrbitFamily
import Mathlib.GroupTheory.SemidirectProduct

/-! Ordinary automorphisms reordering the peripheral classes under Scott's Lie rank test. -/

namespace ZilberPink.MeridianOrbit

open Set Function Arithmetic Trace Coordinates GroupRigidity
noncomputable section

variable {G B : Type} [Group G] [Group B] (α : B →* MulAut G)

theorem semidirect_split : SplitExact (SemidirectProduct.inl : G →* SemidirectProduct G B α)
    SemidirectProduct.rightHom SemidirectProduct.inr :=
  ⟨SemidirectProduct.inl_injective,SemidirectProduct.range_inl_eq_ker_rightHom,SemidirectProduct.rightHom_inr⟩

theorem semidirect_action (g : B) : (semidirect_split α).conjugation (SemidirectProduct.inr g) = α g := by
  ext u
  apply (semidirect_split α).faithful
  rw [(semidirect_split α).conjugation_val,SemidirectProduct.inl_aut,map_inv]

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {r m n : ℕ} {M : ProjectiveModel X m}
  {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
  {u : Fin n → M.Loops z} (c : Scott.Circuit u)
  (hr : ∑ j, lieCodim V z (V.piMatrices (M.point z) (u j)) ≤ 2 * V.monodromyDimension z)
  (hl : ∀ j, ∃ k : ℕ, 0 < k ∧ (D.moving.variation.dyadicPi z (eta _ (u j)) ^ k - 1)^D.s = 0)

include c hr hl in
/-- No finiteness hypothesis on B or continuity hypothesis on its action is needed. -/
theorem finite_of_reorders (β : B →* MulAut (M.Loops z)) (hb : ∀ b, Reorders (β b) u) :
    (traceOrbit β (fun g => (V.integerPiMatrices z g).trace)).Finite := by
  let S := semidirect_split β
  have hf := M.fundamental_fg hs (M.point z)
  have he := finite_of_rigidity D c hr hl (S.completed hf).conjugation
    ((S.completed hf).continuous_action (completedMap_continuous _))
    (reorders_completed S hf (fun b => (semidirect_action β b).symm ▸ hb b))
  have h : (traceOrbit S.conjugation (fun g => (V.integerPiMatrices z g).trace)).Finite := by
    refine (S.finite_orbit_iff hf (V.continuous_matrixTrace z) (f := fun a : ℤ => (a:ℚ_[2]))
      Int.cast_injective ?_).mp he
    intro a
    change (dyadic (V.integerPiMatrices z) (eta _ a)).trace = _
    rw [dyadic_eta,←AddMonoidHom.map_trace]
    rfl
  refine h.subset ?_
  rintro _ ⟨b,rfl⟩
  refine ⟨SemidirectProduct.inr b,?_⟩
  dsimp only
  rw [semidirect_action]

end
end ZilberPink.MeridianOrbit
