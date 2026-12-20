import ZilberPink.PlaneComparisonSpectrum

/-! The positive integral shifts of the adjoint action of a normalized residue are invertible. -/

namespace ZilberPink.Fuchsian.RegularSingular

open Set Filter Function Matrix Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

def shift (A : Mat r) (n : ℕ) : Mat r →ₗ[ℂ] Mat r :=
  (n:ℂ) • LinearMap.id - LinearMap.mulLeft ℂ A + LinearMap.mulRight ℂ A

theorem shift_surjective {A : Mat r} (hA : UnitSpectrum A) {n : ℕ} (hn : 0 < n) :
    Surjective (shift A n) := by
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro T he
  change (n:ℂ) • T - A*T + T*A = 0 at he
  by_contra ht
  have hk : A*T = (1:ℂ) • (T*((n:ℂ) • (1 : Mat r) + A)) := by
    rw [mul_add,mul_smul_comm,mul_one,one_smul]
    rw [sub_add_eq_add_sub,sub_eq_zero] at he
    exact he.symm
  obtain ⟨c,hc,hd⟩ := Arithmetic.scaled_intertwiner_eigenvalue _ _ _ one_ne_zero ht hk
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  obtain ⟨u,hu⟩ := hd.exists_hasEigenvector
  have h' := hv.apply_eq_smul
  change ((n:ℂ) • (1 : Mat r) + A).mulVec v = c • v at h'
  rw [add_mulVec,smul_mulVec,one_mulVec] at h'
  have h : A.mulVec v = (c-(n:ℂ)) • v := by rw [sub_smul,←h',add_sub_cancel_left]
  obtain ⟨a,ha,_,ha'⟩ := hA v _ hv.2 h
  obtain ⟨b,_,hb,hb'⟩ := hA u _ hu.2 hu.apply_eq_smul
  rw [one_mul] at hb'
  rw [hb'] at ha'
  have hh : b - (n:ℚ) = a := by exact_mod_cast ha'
  have hp : (1:ℚ) ≤ n := by exact_mod_cast hn
  linarith

def coefficients (A : ℕ → Mat r) (n : ℕ) : Mat r :=
  if n = 0 then 1 else Function.invFun (shift (A 0) n)
    (∑ i : Fin n, A (n-i.val) * coefficients A i.val)
termination_by n

@[simp] theorem coefficients_zero (A : ℕ → Mat r) : coefficients A 0 = 1 := by
  rw [coefficients,if_pos rfl]

theorem recursion {A : ℕ → Mat r} (ha : UnitSpectrum (A 0)) (n : ℕ) :
    (n:ℂ) • coefficients A n - A 0 * coefficients A n + coefficients A n * A 0 =
      ∑ i ∈ Finset.range n, A (n-i) * coefficients A i := by
  by_cases h : n = 0
  · subst n
    simp
  change shift (A 0) n (coefficients A n) = _
  rw [coefficients,if_neg h,Function.rightInverse_invFun (shift_surjective ha (Nat.pos_of_ne_zero h))]
  exact Fin.sum_univ_eq_sum_range (fun i => A (n-i) * coefficients A i) n

theorem convolution {A : ℕ → Mat r} (ha : UnitSpectrum (A 0)) (n : ℕ) :
    (n:ℂ) • coefficients A n =
      (∑ i ∈ Finset.range (n+1), A i * coefficients A (n-i)) - coefficients A n * A 0 := by
  have he : (∑ i ∈ Finset.range (n+1), A i * coefficients A (n-i)) =
      ∑ i ∈ Finset.range (n+1), A (n-i) * coefficients A i := by
    rw [←Finset.sum_range_reflect (fun i => A i * coefficients A (n-i))]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [he,Finset.sum_range_succ,tsub_self,←recursion ha]
  abel

end
end ZilberPink.Fuchsian.RegularSingular
