import ZilberPink.CMGenerator

/-!
# An integral equation at a zero of a modular function
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {q f g : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

open Polynomial

/-- The leading coefficient must be a unit of the algebraic integers.
The proof works over that ring throughout. -/
theorem Generator.integral {j : ℂ → ℂ} {s : ℕ} (G : Generator q s j)
    (h : Modular f) (ht : Term q n f a) (ha : a ≠ 0) (hi : a⁻¹ ∈ O)
    {z : ℂ} (hz : 0 < z.im) (hf : f z = 0) : IsIntegral ℤ (j z) := by
  cases n with
  | zero =>
    have hh : Tendsto f cusp (𝓝 a) := by
      simpa only [show cleared q 0 f = f from funext fun _ => by simp [cleared]] using ht.limit
    exact (ha ((h.constant hh z hz).symm.trans hf)).elim
  | succ n =>
    obtain ⟨k,hk⟩ := G.orders h ht ha
    obtain ⟨p,hp,he⟩ := G.polynomial (h.subtractPower G.modular a k) (G.subtractPower ht hk)
    let b : O := ⟨a⁻¹,hi⟩
    have hpk : p.natDegree < k := lt_of_mul_lt_mul_left (by omega : s*p.natDegree < s*k) (Nat.zero_le _)
    have hd : (C b * p).natDegree < k := (natDegree_C_mul_le ..).trans_lt hpk
    have hm : (X ^ k + C b * p).Monic := monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hd))
    have hu : IsIntegral O (j z) := by
      refine ⟨_,hm,?_⟩
      change aeval (j z) (X ^ k + C b * p) = 0
      rw [map_add,map_mul,map_pow,aeval_X,aeval_C,he z hz]
      change j z ^ k + a⁻¹ * (f z - a * j z ^ k) = 0
      rw [hf]
      field_simp
      ring
    exact isIntegral_trans _ hu

end CM
end
end ZilberPink.Legendre
