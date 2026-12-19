import ZilberPink.AVSSpan

/-!
# Changing fields for polynomial dependencies among integer-valued functions
-/

namespace ZilberPink.Tannakian

open Set
noncomputable section

variable {G I K : Type} [Field K] [CharZero K]

def castFun (R : Type) [Ring R] (f : G → ℤ) : G → R := fun g => f g

omit [CharZero K] in
private theorem integral_monomials (s : I → G → ℤ) {f : G → ℂ}
    (h : f ∈ Submonoid.closure (range fun i => castFun ℂ (s i))) :
    ∃ u : G → ℤ, f = castFun ℂ u ∧
      castFun K u ∈ Algebra.adjoin K (range fun i => castFun K (s i)) := by
  let V := Algebra.adjoin K (range fun i => castFun K (s i))
  induction h using Submonoid.closure_induction with
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact ⟨s i,rfl,Algebra.subset_adjoin (mem_range_self i)⟩
  | one =>
    refine ⟨1,funext fun _ => Int.cast_one.symm,?_⟩
    rw [show castFun K (1 : G → ℤ) = 1 from funext fun _ => Int.cast_one]
    exact V.one_mem
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl,hu⟩ := hx
    obtain ⟨v,rfl,hv⟩ := hy
    refine ⟨u*v,funext fun _ => (Int.cast_mul _ _).symm,?_⟩
    rw [show castFun K (u * v) = castFun K u * castFun K v from funext fun _ => Int.cast_mul _ _]
    exact V.mul_mem hu hv

private theorem map_int (ξ : ℂ →ₗ[ℚ] K) (n : ℤ) : ξ (n : ℂ) = ξ 1 * (n : K) := by
  simpa only [zsmul_eq_mul,mul_one,mul_comm (n : K)] using map_zsmul ξ n (1 : ℂ)

theorem adjoin_change_field (s : I → G → ℤ) (f : G → ℤ)
    (h : castFun ℂ f ∈ Algebra.adjoin ℂ (range fun i => castFun ℂ (s i))) :
    castFun K f ∈ Algebra.adjoin K (range fun i => castFun K (s i)) := by
  let V := Algebra.adjoin K (range fun i => castFun K (s i))
  have ha (g : G → ℂ) (hg : g ∈ (Algebra.adjoin ℂ (range fun i => castFun ℂ (s i))).toSubmodule) :
      ∀ ξ : ℂ →ₗ[ℚ] K, ξ ∘ g ∈ V := by
    rw [Algebra.adjoin_eq_span] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,rfl,hu⟩ := integral_monomials (K := K) s hx
      intro ξ
      rw [show ξ ∘ castFun ℂ u = ξ 1 • castFun K u from funext fun _ => map_int _ _]
      exact V.smul_mem hu _
    | zero => intro ξ; rw [show ξ ∘ (0 : G → ℂ) = 0 from funext fun _ => map_zero ξ]; exact V.zero_mem
    | add x y _ _ hx hy =>
      intro ξ
      rw [show ξ ∘ (x+y) = ξ ∘ x + ξ ∘ y from funext fun _ => map_add _ _ _]
      exact V.add_mem (hx ξ) (hy ξ)
    | smul c x _ hx => exact fun ξ => hx (ξ.comp (LinearMap.mulLeft ℚ c))
  obtain ⟨u,hu⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let ξ := (Algebra.linearMap ℚ K).comp u
  have he : u 1 = 1 := by simpa using DFunLike.congr_fun hu 1
  have hξ : ξ 1 = 1 := by simp [ξ,he]
  rw [← show ξ ∘ castFun ℂ f = castFun K f from
    funext fun g => (map_int ξ (f g)).trans (by rw [hξ,one_mul]; rfl)]
  exact ha _ h ξ

end
end ZilberPink.Tannakian
