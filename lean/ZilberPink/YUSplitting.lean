import ZilberPink.YUKernel

/-!
# Reduction to splitting an invariant line

When the quotient action is trivial, a matrix fixing
the kernel pointwise is a shear. If a quotient vector
has a lift fixed by those matrices, the splitting
hypothesis asks for a lift fixed by all loops.
-/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords
open scoped Pointwise

variable {m q : ℕ} {π : Vec m →ₗ[ℂ] Vec q} {S : Set (Mat m)}

theorem exists_shear (hπ : Function.Surjective π) {A : Mat m}
    (hq : ∀ t, π (A.mulVec t) = π t) (hj : ∀ x ∈ π.ker, A.mulVec x = x) :
    ∃ x, A = LinearMap.toMatrix' (shear π (translation π x)) := by
  obtain ⟨L,hL⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have he (v : Vec q) : π (L v) = v := LinearMap.congr_fun hL v
  let u := (A.mulVecLin - LinearMap.id).comp L
  have hu : u.range ≤ π.ker := by
    rintro _ ⟨v,rfl⟩
    change π (A.mulVec (L v) - L v) = 0
    rw [map_sub,hq,sub_self]
  obtain ⟨x,hx⟩ := translation_onto π u hu
  refine ⟨x,Matrix.ext_iff_mulVec.mpr fun t => ?_⟩
  have hk : t - L (π t) ∈ π.ker := by
    change π (t - L (π t)) = 0
    rw [map_sub,he,sub_self]
  have ht := hj _ hk
  rw [Matrix.mulVec_sub] at ht
  rw [LinearMap.toMatrix'_mulVec,shear_apply,hx]
  change A.mulVec t = t + (A.mulVec (L (π t)) - L (π t))
  rw [sub_eq_iff_eq_add.mp ht]
  abel

def fixesKernel (π : Vec m →ₗ[ℂ] Vec q) (S : Set (Mat m)) : Set (Mat m) :=
  {A | A ∈ affine S ∧ A⁻¹ ∈ affine S ∧
    (∀ t, π (A.mulVec t) = π t) ∧ ∀ x ∈ π.ker, A.mulVec x = x}

theorem exists_realized (hπ : Function.Surjective π) {A : Mat m} (hA : A ∈ fixesKernel π S) :
    ∃ x ∈ realized π S, A = LinearMap.toMatrix' (shear π (translation π x)) := by
  obtain ⟨x,rfl⟩ := exists_shear hπ hA.2.2.1 hA.2.2.2
  have he : LinearMap.toMatrix' (shear π (translation π x)) *
      LinearMap.toMatrix' (shear π (-translation π x)) = 1 := by
    let f : Module.End ℂ (Vec m) ≃ₐ[ℂ] Mat m := Matrix.toLinAlgEquiv'.symm
    change f _ * f _ = 1
    rw [← map_mul,shear_inv π _ (translation_ker π x),map_one]
  exact ⟨x,⟨hA.1,Matrix.inv_eq_right_inv he ▸ hA.2.1⟩,rfl⟩

def LiftsFixed (π : Vec m →ₗ[ℂ] Vec q) (S : Set (Mat m)) : Prop :=
  ∀ w, (∀ A ∈ fixesKernel π S, A.mulVec w = w) →
    ∃ u, π u = π w ∧ ∀ A ∈ S, A.mulVec u = u

theorem hasShears_of_liftsFixed {R : Type*} [Ring R] [Algebra ℂ R] [Module R π.ker]
    [IsScalarTower ℂ R π.ker] [IsSimpleModule R π.ker]
    (hπ : Function.Surjective π) (h₁ : 1 ∈ S) (hm : S * S ⊆ S)
    (hR : Submodule.span ℂ (kernelActions π S R) = ⊤)
    (hn : ∀ w, (∀ A ∈ S, A.mulVec w = w) → w = 0)
    (hl : LiftsFixed π S) : HasShears π S := by
  refine hasShears_of_simple_kernel h₁ hm hR fun v hv => ?_
  obtain ⟨w,rfl⟩ := hπ v
  obtain ⟨u,hu,hu'⟩ := hl w fun A hA => by
    obtain ⟨x,hx,rfl⟩ := exists_realized hπ hA
    rw [LinearMap.toMatrix'_mulVec,shear_apply,hv x hx,add_zero]
  rw [← hu,hn _ hu',map_zero]

end ZilberPink.PairedFlags
