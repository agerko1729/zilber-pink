import ZilberPink.ABGOrbit

/-!
# The action on the enlarged lattice

Precomposing by a group element permutes the generating
rows. Duality then gives a left action preserving the
image of the original lattice.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

theorem row_mul (g h : Γ) : A.row (g*h) = (A.row g).comp (A.ρ h).toLinearMap := by
  ext v
  change A.e (A.ρ (g*h) v) = A.e (A.ρ g (A.ρ h v))
  rw [map_mul]
  rfl

theorem precomp_mem (g : Γ) (l : A.rows) : l.val.comp (A.ρ g).toLinearMap ∈ A.rows := by
  have h : A.rows ≤ A.rows.comap (A.ρ g).toLinearMap.dualMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change (A.row t).comp (A.ρ g).toLinearMap ∈ A.rows
    rw [← A.row_mul]
    exact A.row_mem _
  exact h l.property

def precomp (g : Γ) : A.rows →ₗ[R] A.rows :=
  ((A.ρ g).toLinearMap.dualMap.comp A.rows.subtype).codRestrict A.rows (A.precomp_mem g)

theorem precomp_translated (g h : Γ) : A.precomp g (A.translated h) = A.translated (h*g) :=
  Subtype.ext (A.row_mul h g).symm

def act (g : Γ) : A.Enlargement →ₗ[R] A.Enlargement := (A.precomp g).dualMap

theorem act_apply (g : Γ) (x : A.Enlargement) (l : A.rows) : A.act g x l = x (A.precomp g l) := rfl

@[simp] theorem act_translated (g h : Γ) (x : A.Enlargement) :
    A.act g x (A.translated h) = x (A.translated (h*g)) := by rw [act_apply,precomp_translated]

@[simp] theorem act_embedding (g : Γ) (x : E) : A.act g (A.embedding x) = A.embedding (A.ρ g x) := by
  ext l
  rfl

@[simp] theorem act_one (x : A.Enlargement) : A.act 1 x = x := by
  apply LinearMap.ext_on A.span_translated
  rintro _ ⟨g,rfl⟩
  rw [act_translated,mul_one]

theorem act_mul (g h : Γ) (x : A.Enlargement) : A.act (g*h) x = A.act g (A.act h x) := by
  apply LinearMap.ext_on A.span_translated
  rintro _ ⟨t,rfl⟩
  rw [act_translated,act_translated,act_translated,mul_assoc]

def enlargedAction : Γ →* (A.Enlargement ≃ₗ[R] A.Enlargement) where
  toFun g := { A.act g with
    invFun := A.act g⁻¹
    left_inv := fun x => by change A.act g⁻¹ (A.act g x) = x; rw [← act_mul,inv_mul_cancel,act_one]
    right_inv := fun x => by change A.act g (A.act g⁻¹ x) = x; rw [← act_mul,mul_inv_cancel,act_one] }
  map_one' := LinearEquiv.ext A.act_one
  map_mul' g h := LinearEquiv.ext (A.act_mul g h)

end Action

end
end ZilberPink.DyadicOrbit
