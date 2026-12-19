import ZilberPink.ABWKernel

/-!
# Removing the common annihilator

The reduced action is free of finite rank over the
dyadic integers and its rows separate by construction.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

abbrev Reduced := E ⧸ A.annihilator

private def descend (g : Γ) : A.Reduced →ₗ[R] A.Reduced :=
  A.annihilator.mapQ A.annihilator (A.ρ g).toLinearMap (A.stable_annihilator g)

private theorem descend_one (v : A.Reduced) : A.descend 1 v = v := by
  obtain ⟨x,rfl⟩ := A.annihilator.mkQ_surjective v
  change A.annihilator.mkQ (A.ρ 1 x) = _
  rw [map_one]
  rfl

private theorem descend_mul (g h : Γ) (v : A.Reduced) : A.descend (g*h) v = A.descend g (A.descend h v) := by
  obtain ⟨x,rfl⟩ := A.annihilator.mkQ_surjective v
  change A.annihilator.mkQ (A.ρ (g*h) x) = A.annihilator.mkQ (A.ρ g (A.ρ h x))
  rw [map_mul]
  rfl

private def reducedHom : Γ →* (A.Reduced ≃ₗ[R] A.Reduced) where
  toFun g := { A.descend g with
    invFun := A.descend g⁻¹
    left_inv := fun x => by change A.descend g⁻¹ (A.descend g x) = x; rw [← descend_mul,inv_mul_cancel,descend_one]
    right_inv := fun x => by change A.descend g (A.descend g⁻¹ x) = x; rw [← descend_mul,mul_inv_cancel,descend_one] }
  map_one' := LinearEquiv.ext A.descend_one
  map_mul' g h := LinearEquiv.ext (A.descend_mul g h)

theorem row_one : A.row 1 = A.e := by
  unfold row
  rw [map_one]
  rfl

def reduced : Action Γ A.Reduced := ⟨A.reducedHom,A.annihilator.liftQ A.e (by rw [← A.row_one]; exact iInf_le _ _)⟩

theorem reduced_row (g : Γ) (v : E) : A.reduced.row g (A.annihilator.mkQ v) = A.row g v := rfl

theorem reduced_separates : A.reduced.Separates := by
  intro v hv
  obtain ⟨x,rfl⟩ := A.annihilator.mkQ_surjective v
  exact (Submodule.Quotient.mk_eq_zero _).mpr (A.mem_annihilator.mpr hv)

instance reduced_finite [Module.Finite R E] : Module.Finite R A.Reduced := inferInstanceAs (Module.Finite R (E ⧸ A.annihilator))

instance reduced_free [Module.Finite R E] : Module.Free R A.Reduced := by
  letI : Module.IsTorsionFree R A.Reduced := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro c x hc
    by_cases h : c = 0
    · exact .inl h
    right
    apply A.reduced_separates
    intro g
    have he := congrArg (A.reduced.row g) hc
    rw [map_smul,map_zero,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left h
  exact Module.free_of_finite_type_torsion_free'

theorem reduced_killed {D : Submodule R E} {m j : ℕ} (hc : A.Captures m j D) (hD : D ≤ A.annihilator) :
    A.reduced.Killed m j := by
  intro v hv
  obtain ⟨x,rfl⟩ := A.annihilator.mkQ_surjective v
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (hc x (A.mem_bandKernel.mpr hv))
  have hz : A.annihilator.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hD ha)
  rw [← map_smul,← he,map_add,hz,zero_add]
  exact map_multiples _ hb

end Action

end
end ZilberPink.DyadicOrbit
