import ZilberPink.ACWSeparate

/-!
# Spanning a subquotient by the common spectral pieces

Eliminating two different labels expresses the original
projection as a linear combination of projections with
strictly smaller spectral support.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

theorem common_span (e : Vec r →ₗ[ℂ] Vec r) (U : Submodule ℂ (Vec r)) (R : Vec r → Vec r → Prop)
    (f g : Vec r → Vec r) (a b : Fin r → ℤ) (A B : Vec r → Vec r)
    (hf : ∀ u, f u = 0 → u = 0)
    (hstep : ∀ u v, R u v → ∀ j : ℤ, R (A u - (j:ℂ) • u) (B v - (j:ℂ) • v))
    (ha : ∀ u (j:ℤ) i, f (A u - (j:ℂ) • u) i = ((a i-j:ℤ):ℂ) * f u i)
    (hb : ∀ u (j:ℤ) i, g (B u - (j:ℂ) • u) i = ((b i-j:ℤ):ℂ) * g u i)
    (hU : ∀ u v i, R u v → (∀ j, f u j ≠ 0 → a j = a i) → (∀ j, g v j ≠ 0 → b j = a i) → e u ∈ U)
    (u v : Vec r) (huv : R u v) : e u ∈ U := by
  classical
  have H (S : Finset ℤ) : ∀ u v, R u v → Supported f a u S → Supported g b v S → e u ∈ U := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro u v huv hu hv
      by_cases he : ∃ i, f u i ≠ 0
      swap
      · push Not at he
        rw [hf u (funext he),map_zero]
        exact U.zero_mem
      obtain ⟨i,hi⟩ := he
      by_cases ht : ∀ t ∈ S, t = a i
      · exact hU u v i huv (fun j hj => ht _ (hu j hj)) (fun j hj => ht _ (hv j hj))
      push Not at ht
      obtain ⟨t,ht,hne⟩ := ht
      have he (k) (hk : k ∈ S) : e (A u) - (k:ℂ) • e u ∈ U := by
        rw [← map_smul,← map_sub]
        exact ih (S.erase k) (Finset.erase_ssubset hk) _ _ (hstep u v huv k)
          (hu.remove (ha u k)) (hv.remove (hb v k))
      have hm := U.sub_mem (he (a i) (hu i hi)) (he t ht)
      rw [show e (A u) - (a i:ℂ) • e u - (e (A u) - (t:ℂ) • e u) =
        ((t:ℂ) - a i) • e u by module] at hm
      exact (U.smul_mem_iff (sub_ne_zero.mpr (Int.cast_injective.ne hne))).mp hm
  exact H (Finset.univ.image a ∪ Finset.univ.image b) u v huv
    (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

end
end ZilberPink.Coordinates.SplitLimit
