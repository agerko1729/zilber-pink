import ZilberPink.ReflectionMoments

/-!
# Equality of all word traces from one rank-one perturbation
-/

namespace ZilberPink.Reflection

open Scott
noncomputable section

variable {K G : Type} [Field K] [Group G] {r : ℕ}
    (A R B S X Y : Mat K r)

private def Agree : Prop :=
  (∀ n : ℕ, (A^n * X).trace = (B^n * Y).trace) ∧
  (∀ n m : ℕ, (A^n * X * A^m * R).trace = (B^n * Y * B^m * S).trace)

private theorem step_first (h : Agree A R B S X Y) : Agree A R B S (X*A) (Y*B) := by
  constructor
  · intro n
    rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_comm _ A,Matrix.trace_mul_comm _ B,
      ← mul_assoc,← mul_assoc,← pow_succ',← pow_succ']
    exact h.1 _
  intro n m
  simpa only [pow_succ',mul_assoc] using h.2 n (m+1)

private theorem mark_next (h : Contracts R) (n m : ℕ) :
    (A^n * (X * (1+R)) * A^m * R).trace =
      (A^n * X * A^m * R).trace + (A^m * R).trace * (A^n * X * R).trace := by
  have he : A^n * (X * (1+R)) * A^m * R = A^n * X * A^m * R + (A^n * X) * (R * A^m * R) := by
    rw [mul_add,mul_one,mul_add,add_mul,add_mul]
    simp only [mul_assoc]
  rw [he,h,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]

private theorem step_second (h : Agree A R B S X Y) (hr : Contracts R) (hs : Contracts S)
    (hm : ∀ n : ℕ, (A^n * R).trace = (B^n * S).trace) :
    Agree A R B S (X*(1+R)) (Y*(1+S)) := by
  have ht (n : ℕ) : (A^n * X * R).trace = (B^n * Y * S).trace := by
    simpa only [pow_zero,mul_one] using h.2 n 0
  constructor
  · intro n
    rw [← mul_assoc,← mul_assoc,mul_add,mul_add,mul_one,mul_one,Matrix.trace_add,Matrix.trace_add,h.1,ht]
  intro n m
  rw [mark_next _ _ _ hr,mark_next _ _ _ hs,h.2,hm,ht]

variable [CharZero K]

theorem equal_positive (ρ τ : G →* Mat K r) (a b : G)
    (hr : Contracts (ρ b - 1)) (hs : Contracts (τ b - 1))
    (ha : ∀ n : ℕ, (ρ (a^n)).trace = (τ (a^n)).trace) (hb : (ρ b).trace = (τ b).trace)
    (hc : ∀ n : ℕ, (ρ ((a*b)^n)).trace = (τ ((a*b)^n)).trace)
    {g : G} (hg : g ∈ Submonoid.closure ({a,b} : Set G)) : (ρ g).trace = (τ g).trace := by
  let R := ρ b - 1
  let S := τ b - 1
  have hR : 1+R = ρ b := add_sub_cancel _ _
  have hS : 1+S = τ b := add_sub_cancel _ _
  have he (n : ℕ) : (ρ a ^ n).trace = (τ a ^ n).trace := by rw [← map_pow,← map_pow,ha]
  have ht : ∀ n : ℕ, (ρ a ^ n * R).trace = (τ a ^ n * S).trace :=
    moments hr hs he (by rw [Matrix.trace_sub,Matrix.trace_sub,hb])
      (fun n => by rw [hR,hS,← map_mul,← map_mul,← map_pow,← map_pow,hc])
  have h : Agree (ρ a) R (τ a) S (ρ g) (τ g) := by
    induction hg using Submonoid.closure_induction_right with
    | one =>
      constructor
      · simpa only [map_one,mul_one] using he
      intro n m
      simpa only [map_one,mul_one,← pow_add] using ht (n+m)
    | mul_right x _ y hy h =>
      rw [map_mul,map_mul]
      rcases hy with rfl | rfl
      · exact step_first _ _ _ _ _ _ h
      rw [← hR,← hS]
      exact step_second _ _ _ _ _ _ h hr hs ht
  simpa only [pow_zero,one_mul] using h.1 0

end
end ZilberPink.Reflection
