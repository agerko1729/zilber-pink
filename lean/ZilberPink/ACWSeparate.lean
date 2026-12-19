import ZilberPink.ACWEntries

/-!
# Separating two disjoint lists of eigenvalues

On a common subquotient two actions agree. When the
lifts have disjoint spectral supports, the common
coordinate is zero. Eliminate one eigenvalue at a time.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

def Supported (f : Vec r → Vec r) (a : Fin r → ℤ) (u : Vec r) (S : Finset ℤ) : Prop :=
  ∀ i, f u i ≠ 0 → a i ∈ S

theorem Supported.remove {f : Vec r → Vec r} {u v : Vec r} {S : Finset ℤ} {j : ℤ}
    (h : Supported f a u S) (he : ∀ i, f v i = ((a i-j:ℤ):ℂ) * f u i) :
    Supported f a v (S.erase j) := by
  intro i hi
  rw [he] at hi
  refine Finset.mem_erase.mpr ⟨?_,h i (right_ne_zero_of_mul hi)⟩
  intro ht
  simp [ht] at hi

theorem separate (e : Vec r →ₗ[ℂ] ℂ) (R : Vec r → Vec r → Prop)
    (f g : Vec r → Vec r) (a b : Fin r → ℤ) (A B : Vec r → Vec r)
    (hf : ∀ u, f u = 0 → u = 0) (hg : ∀ u, g u = 0 → u = 0)
    (hr : ∀ u v, R u v → e u = e v)
    (hstep : ∀ u v, R u v → ∀ j : ℤ, R (A u - (j:ℂ) • u) (B v - (j:ℂ) • v))
    (ha : ∀ u (j:ℤ) i, f (A u - (j:ℂ) • u) i = ((a i-j:ℤ):ℂ) * f u i)
    (hb : ∀ u (j:ℤ) i, g (B u - (j:ℂ) • u) i = ((b i-j:ℤ):ℂ) * g u i)
    (u v : Vec r) (huv : R u v) (hd : ∀ i j, f u i ≠ 0 → g v j ≠ 0 → a i ≠ b j) :
    e u = 0 := by
  classical
  have H (S : Finset ℤ) : ∀ u v, R u v → Supported f a u S → Supported g b v S →
      (∀ i j, f u i ≠ 0 → g v j ≠ 0 → a i ≠ b j) → e u = 0 := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro u v huv hu hv hd
      by_cases he : ∃ i, f u i ≠ 0
      swap
      · push Not at he
        rw [hf u (funext he),map_zero]
      by_cases he' : ∃ j, g v j ≠ 0
      swap
      · push Not at he'
        rw [hr u v huv,hg v (funext he'),map_zero]
      obtain ⟨i,hi⟩ := he
      obtain ⟨j,hj⟩ := he'
      have hmul (t) (ht : t ∈ S) : e (A u) = (t:ℂ)*e u := by
        have he := ih (S.erase t) (Finset.erase_ssubset ht) _ _ (hstep u v huv t)
          (hu.remove (ha u t)) (hv.remove (hb v t)) (by
            intro i j hi hj
            rw [ha] at hi
            rw [hb] at hj
            exact hd i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj))
        simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using he
      by_contra hn
      have he := mul_right_cancel₀ hn ((hmul _ (hu i hi)).symm.trans (hmul _ (hv j hj)))
      exact hd i j hi hj (Int.cast_injective he)
  exact H (Finset.univ.image a ∪ Finset.univ.image b) u v huv
    (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hd

end
end ZilberPink.Coordinates.SplitLimit
