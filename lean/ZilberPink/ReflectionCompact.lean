import ZilberPink.ReflectionWords
import ZilberPink.AOStabilizer
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Extending positive word traces to a compact group
-/

namespace ZilberPink.Reflection

open Scott Set

variable {K G : Type} [Field K] [Group G] {r : ℕ} {ρ τ : G →* Mat K r} {a b : G}

def Same (ρ τ : G →* Mat K r) (a : G) : Prop :=
  ∀ n : ℕ, (ρ (a^n)).trace = (τ (a^n)).trace

theorem Same.swap (h : Same ρ τ (a*b)) : Same ρ τ (b*a) := by
  intro n
  have he : (b*a)^n = b*(a*b)^n*b⁻¹ := by
    have := map_pow (MulAut.conj b) (a*b) n
    simpa only [MulAut.conj_apply,← mul_assoc,mul_inv_cancel_right] using this.symm
  have ht (σ : G →* Mat K r) : (σ ((b*a)^n)).trace = (σ ((a*b)^n)).trace := by
    rw [he,map_mul,Matrix.trace_mul_comm,← map_mul,inv_mul_cancel_left]
  rw [ht,ht,h]

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

theorem Same.inv (h : Same ρ τ a) (hρ : Continuous ρ) (hτ : Continuous τ) : Same ρ τ a⁻¹ := by
  intro n
  have hmem : a⁻¹^n ∈ closure (range fun k : ℕ => a^k) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-(n:ℤ),by simp⟩
  refine closure_minimal ?_ (isClosed_eq hρ.matrix_trace hτ.matrix_trace) hmem
  rintro _ ⟨k,rfl⟩
  exact h k

variable [CharZero K]

theorem equal_dense (hρ : Continuous ρ) (hτ : Continuous τ)
    (hgen : Dense (Subgroup.closure ({a,b} : Set G) : Set G))
    (hr : Contracts (ρ b - 1)) (hs : Contracts (τ b - 1))
    (ha : Same ρ τ a) (hb : Same ρ τ b) (hc : Same ρ τ (a*b)) (g : G) :
    (ρ g).trace = (τ g).trace := by
  refine closure_minimal ?_ (isClosed_eq hρ.matrix_trace hτ.matrix_trace)
    (dense_submonoidClosure_iff_subgroupClosure.mpr hgen g)
  exact fun u hu => equal_positive ρ τ a b hr hs ha (by simpa only [pow_one] using hb 1) hc hu

theorem equal_three (hρ : Continuous ρ) (hτ : Continuous τ)
    (hgen : Dense (Subgroup.closure ({a,b} : Set G) : Set G))
    (ha : Same ρ τ a) (hb : Same ρ τ b) (hc : Same ρ τ (a*b))
    (h : ∃ t ∈ ({a,b,a*b} : Set G), Contracts (ρ t - 1) ∧ Contracts (τ t - 1)) (g : G) :
    (ρ g).trace = (τ g).trace := by
  rcases h with ⟨t,h₁ | h₂ | h₃,hr,hs⟩
  · subst t
    exact equal_dense hρ hτ (by rwa [pair_comm]) hr hs hb ha hc.swap g
  · subst t
    exact equal_dense hρ hτ hgen hr hs ha hb hc g
  change t = a*b at h₃
  subst t
  let H := Subgroup.closure ({a⁻¹,a*b} : Set G)
  have hm : a⁻¹ ∈ H := Subgroup.subset_closure (by simp)
  have hk : Subgroup.closure ({a,b} : Set G) ≤ H := (Subgroup.closure_le H).mpr (by
    rintro t (ht | ht)
    · subst t
      exact (Subgroup.inv_mem_iff _).mp hm
    change t = b at ht
    subst t
    simpa only [inv_mul_cancel_left] using H.mul_mem hm (Subgroup.subset_closure (show a*b ∈ ({a⁻¹,a*b} : Set G) by simp)))
  exact equal_dense hρ hτ (hgen.mono hk) hr hs (ha.inv hρ hτ) hc (by rwa [inv_mul_cancel_left]) g

end ZilberPink.Reflection
