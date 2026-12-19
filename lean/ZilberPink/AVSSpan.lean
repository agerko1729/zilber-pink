import ZilberPink.AKColumns

/-!
# Integral spanning families over coefficient fields

A rational linear map on complex scalars takes the
complex span into the span over the target field.
-/

namespace ZilberPink.Arithmetic

open Set

variable {r : ℕ} {I K : Type*} [Field K] [CharZero K]

theorem integral_span_top (v : I → Fin r → ℤ)
    (he : Submodule.span ℂ (range fun j i => (v j i : ℂ)) = ⊤) :
    Submodule.span K (range fun j i => (v j i : K)) = ⊤ := by
  let U := Submodule.span K (range fun j i => (v j i : K))
  have h (x : Fin r → ℂ) (hx : x ∈ Submodule.span ℂ (range fun j i => (v j i : ℂ))) :
      ∀ f : ℂ →ₗ[ℚ] K, f ∘ x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro f
      have hh : f ∘ (fun i => (v j i : ℂ)) = f 1 • (fun i => (v j i : K)) := by
        funext i
        change f (v j i : ℂ) = f 1 * (v j i : K)
        rw [mul_comm, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul, mul_one]
      rw [hh]
      exact U.smul_mem _ (Submodule.subset_span (mem_range_self j))
    | zero =>
      intro f
      rw [show f ∘ (0 : Fin r → ℂ) = 0 from funext fun _ => map_zero f]
      exact U.zero_mem
    | add x y _ _ hx hy =>
      intro f
      rw [show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _]
      exact U.add_mem (hx f) (hy f)
    | smul c x _ hx =>
      intro f
      exact hx (f.comp (LinearMap.mulLeft ℚ c))
  obtain ⟨g, hg⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let f := (Algebra.linearMap ℚ K).comp g
  have hf : f 1 = 1 := by
    have ht : g (algebraMap ℚ ℂ 1) = 1 := LinearMap.congr_fun hg 1
    change algebraMap ℚ K (g 1) = 1
    rw [map_one] at ht
    rw [ht, map_one]
  apply top_unique
  rw [← (Pi.basisFun K (Fin r)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hh : f ∘ Pi.single i (1 : ℂ) = Pi.single i (1 : K) := by
    ext j
    by_cases e : j = i
    · subst j
      simp [hf]
    simp [e]
  rw [Pi.basisFun_apply, ← hh]
  exact h _ (by rw [he]; exact Submodule.mem_top) f

end ZilberPink.Arithmetic
