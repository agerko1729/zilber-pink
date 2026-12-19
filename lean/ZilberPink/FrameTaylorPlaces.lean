import ZilberPink.FrameTaylorField

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

open NumberField
open scoped NumberField
variable {L : FieldOfConstants} {N k m : ℕ} {x y : ℂ}

/-- N to the power k clears the denominator of x. -/
def Clears (L : FieldOfConstants) (N k : ℕ) (x : ℂ) := (N:ℂ)^k * x ∈ integers L

namespace Clears

theorem nat (L : FieldOfConstants) (N a : ℕ) : Clears L N 0 a := by
  simp [Clears]

theorem mono (hx : Clears L N k x) (hk : k ≤ m) : Clears L N m x := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold Clears
  rw [add_comm,pow_add,mul_assoc]
  exact (integers L).mul_mem ((integers L).pow_mem (natCast_mem _ _) _) hx

theorem mul (hx : Clears L N k x) (hy : Clears L N m y) : Clears L N (k+m) (x*y) := by
  unfold Clears
  rw [pow_add,mul_mul_mul_comm]
  exact (integers L).mul_mem hx hy

theorem sub (hx : Clears L N k x) (hy : Clears L N k y) : Clears L N k (x-y) := by
  unfold Clears
  rw [mul_sub]
  exact (integers L).sub_mem hx hy

theorem pow (hx : Clears L N k x) (q : ℕ) : Clears L N (k*q) (x^q) := by
  unfold Clears
  rw [pow_mul,← mul_pow]
  exact (integers L).pow_mem hx q

theorem sum {I : Type*} {u : I → ℂ} (s : Finset I) (hu : ∀ i ∈ s, Clears L N k (u i)) :
    Clears L N k (∑ i ∈ s, u i) := by
  unfold Clears
  rw [Finset.mul_sum]
  exact (integers L).sum_mem hu

theorem lift (hx : Clears L N k x) (hN : 0 < N) :
    ∃ a : L, (a:ℂ) = x ∧ IsIntegral ℤ ((N:L)^k*a) := by
  have hh := L.div_mem hx.1 (L.toSubalgebra.pow_mem (L.natCast_mem N) k)
  have he : x ∈ L := by simpa [hN.ne'] using hh
  refine ⟨⟨x,he⟩,rfl,IntermediateField.coe_isIntegral_iff.mp ?_⟩
  simpa using hx.2

theorem places [NumberField L] (hx : Clears L N k x) (hN : 0 < N) :
    ∃ a : L, (a:ℂ) = x ∧ ∀ w : FinitePlace L, w a ≤ (w (N:L))⁻¹ ^ k := by
  obtain ⟨a,he,ha⟩ := hx.lift hN
  refine ⟨a,he,fun w => ?_⟩
  have hb : w ((N:L)^k*a) ≤ 1 := by
    rw [← w.norm_embedding_eq]
    let v : 𝓞 L := ⟨_,ha⟩
    exact FinitePlace.norm_le_one L w.maximalIdeal v
  have hn : 0 < w (N:L) := by
    rw [← w.norm_embedding_eq,norm_pos_iff]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN.ne')
  rw [map_mul,map_pow] at hb
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos hn _),mul_comm]
  exact hb

end Clears

theorem finite_exceptions (L : FieldOfConstants) [NumberField L] (N : ℕ) (hn : 0 < N) :
    {w : FinitePlace L | w (N:L) ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hn.ne')

end
end ZilberPink.FrameTaylor
