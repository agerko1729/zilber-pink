import ZilberPink.ReflectionMatrix
import ZilberPink.ScottCompact

/-!
# The rank-one identity under powers, conjugation and limits
-/

namespace ZilberPink.Reflection

open Scott Set

variable {G K : Type} [Group G] [Field K] {r : ℕ}

theorem Contracts.powers {A : Mat K r} (ha : Contracts (A-1)) (k : ℕ) : Contracts (A^k-1) := by
  have h : ∃ Y : Mat K r, A^k-1 = (A-1)*Y := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨Y,hY⟩ := ih
      refine ⟨Y*A+1,?_⟩
      rw [pow_succ,mul_add,← mul_assoc,← hY,mul_one,sub_mul,one_mul,sub_add_sub_cancel]
  obtain ⟨Y,hY⟩ := h
  rw [hY]
  exact ha.right _

theorem Contracts.conj (ρ : G →* Mat K r) (u v : G) (h : Contracts (ρ u - 1)) :
    Contracts (ρ (v*u*v⁻¹) - 1) := by
  have he : ρ (v*u*v⁻¹) - 1 = ρ v * (ρ u - 1) * ρ v⁻¹ := by
    rw [mul_sub,mul_one,sub_mul,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
  rw [he]
  exact (h.left _).right _

theorem contracts_of_closure [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (ρ : G →* Mat K r) (hρ : Continuous ρ) {a b : G}
    (h : b ∈ closure {u : G | ∃ (k : ℕ) (v : G), u = v*a^k*v⁻¹})
    (ha : Contracts (ρ a - 1)) : Contracts (ρ b - 1) := by
  intro X
  have hc : Continuous (fun g => ρ g - 1) := hρ.sub continuous_const
  refine closure_minimal ?_ (isClosed_eq ((hc.matrix_mul continuous_const).matrix_mul hc)
    ((continuous_const.matrix_mul hc).matrix_trace.smul hc)) h
  rintro _ ⟨k,v,rfl⟩
  exact Contracts.conj ρ (a^k) v (map_pow ρ a k ▸ ha.powers k) X

theorem contracts_of_map {L : Type} [Field L] (f : K →+* L) {A : Mat K r}
    (h : Contracts (A.map f)) : Contracts A := by
  intro X
  apply Matrix.map_injective f.injective
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul,h]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,← Matrix.map_mul,← AddMonoidHom.map_trace]

end ZilberPink.Reflection
