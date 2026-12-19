import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Testing fixed operators by conjugation with shears

If all shear conjugates of an operator preserve a step,
and that step misses part of the kernel, each vector in
the step is an eigenvector modulo the kernel. It suffices
to use the shears fixing the vector under consideration.
-/

namespace ZilberPink.PairedFlags

open Set

variable {K E Z : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup Z] [Module K Z]
    (π : E →ₗ[K] Z)

def shear (u : Z →ₗ[K] E) : Module.End K E := 1 + u.comp π

theorem shear_apply (u : Z →ₗ[K] E) (x : E) : shear π u x = x + u (π x) := rfl

theorem shear_inv (u : Z →ₗ[K] E) (hu : u.range ≤ π.ker) :
    shear π u * shear π (-u) = 1 := by
  have h (v : Z) : π (u v) = 0 := hu ⟨v,rfl⟩
  apply LinearMap.ext
  intro x
  change shear π u (shear π (-u) x) = x
  change x + -u (π x) + u (π (x + -u (π x))) = x
  rw [map_add, map_neg, h, neg_zero, add_zero, neg_add_cancel_right]

def PreservesShears (F : Submodule K E) (D : Module.End K E) : Prop :=
  ∀ u : Z →ₗ[K] E, u.range ≤ π.ker → MapsTo (shear π u * D * shear π (-u)) F F

theorem eigen_mod_kernel {F : Submodule K E} {D : Module.End K E}
    (hJ : ¬ π.ker ≤ F) (hD : PreservesShears π F D) {x : E} (hx : x ∈ F) :
    ∃ c : K, π (D x) = c • π x := by
  obtain ⟨v,hv,hv'⟩ := SetLike.not_le_iff_exists.mp hJ
  have hm : D x ∈ F := by
    have h := hD 0 (by simp) hx
    simpa [shear] using h
  have ht : π (D x) ∈ Submodule.span K {π x} := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    have hf' : f (π x) = 0 := (Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span rfl)
    let u := f.smulRight v
    have hu : u.range ≤ π.ker := by
      rintro _ ⟨a,rfl⟩
      exact π.ker.smul_mem _ hv
    have h := hD u hu hx
    change shear π u (D (shear π (-u) x)) ∈ F at h
    have he : shear π (-u) x = x := by
      change x + -(f (π x) • v) = x
      rw [hf', zero_smul, neg_zero, add_zero]
    rw [he, shear_apply] at h
    have ha : f (π (D x)) • v ∈ F := by
      change u (π (D x)) ∈ F
      simpa only [add_sub_cancel_left] using F.sub_mem h hm
    by_contra hn
    exact hv' ((F.smul_mem_iff hn).mp ha)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ht
  exact ⟨c,hc.symm⟩

end ZilberPink.PairedFlags
