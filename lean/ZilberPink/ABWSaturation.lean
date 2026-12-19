import ZilberPink.ABGKernel

/-!
# Saturation and congruences in a dyadic lattice

If vectors of a saturated submodule lie in a smaller
module modulo one positive digit after clearing a
common scalar, then both saturations coincide.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

variable {E : Type} [AddCommGroup E] [Module R E] (D : Submodule R E)

def saturation : Submodule R E where
  carrier := {v | ∃ u : R, u ≠ 0 ∧ u • v ∈ D}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    refine ⟨u*v,mul_ne_zero hu hv,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm u v x]
    exact D.add_mem (D.smul_mem v hx) (D.smul_mem u hy)
  smul_mem' := by
    rintro c x ⟨u,hu,hx⟩
    refine ⟨u,hu,?_⟩
    rw [smul_comm]
    exact D.smul_mem c hx

theorem le_saturation : D ≤ saturation D := fun _ hx => ⟨1,one_ne_zero,by simpa using hx⟩

theorem saturation_le {N : Submodule R E} (hD : D ≤ N) (hN : saturation N ≤ N) : saturation D ≤ N :=
  fun _ ⟨u,hu,he⟩ => hN ⟨u,hu,hD he⟩

theorem saturation_ker (f : E →ₗ[R] R) : saturation f.ker ≤ f.ker := by
  rintro x ⟨a,ha,hx⟩
  change f (a • x) = 0 at hx
  rw [map_smul,smul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left ha

theorem saturation_eq_of_congruent {N : Submodule R E} (hN : saturation N ≤ N) (hFG : N.FG) (hD : D ≤ N)
    {j m : ℕ} (hjm : j < m) (h : ∀ x ∈ N, (2:R)^j • x ∈ D ⊔ multiples E m) : saturation D = N := by
  refine le_antisymm (saturation_le D hD hN) ?_
  apply Submodule.le_of_le_smul_of_le_jacobson_bot hFG (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  intro x hx
  obtain ⟨v,hv,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp (h x hx)
  change v + (2:R)^m • y = (2:R)^j • x at he
  have hy : y ∈ N := hN ⟨(2:R)^m,pow_ne_zero _ two_ne_zero,by
    rw [show (2:R)^m • y = (2:R)^j • x - v by rw [← he]; abel]
    exact N.sub_mem (N.smul_mem _ hx) (hD hv)⟩
  let w := (2:R)^(m-j) • y
  have hw : x - w ∈ saturation D := by
    refine ⟨(2:R)^j,pow_ne_zero _ two_ne_zero,?_⟩
    rw [smul_sub,show w = (2:R)^(m-j) • y from rfl,smul_smul,← pow_add,Nat.add_sub_of_le hjm.le,← he,add_sub_cancel_right]
    exact hv
  have ht : (2:R)^(m-j) ∈ IsLocalRing.maximalIdeal R := by
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    exact dvd_pow_self _ (by omega)
  rw [← sub_add_cancel x w]
  exact Submodule.add_mem_sup hw (Submodule.smul_mem_smul ht hy)

end
end ZilberPink.DyadicOrbit
