import ZilberPink.ODJoin

/-!
# Recovering individual projective factors

Choose a nonzero coordinate in each factor and vary
one coordinate at a time. The comparison scalar in
each factor need not be the same.
-/

namespace ZilberPink.OrbitDescent

variable {J ι : Type} {τ α β : J → Type} [Fintype J]

theorem factors_of_product (x y : ∀ j, τ j → ℂ) (hy : ∀ j, y j ≠ 0)
    (t : ℂ) (ht : t ≠ 0) (he : ∀ b : ∀ j, τ j, ∏ j, x j (b j) = t * ∏ j, y j (b j)) (k : J) :
    ∃ u : ℂ, u ≠ 0 ∧ x k = u • y k := by
  classical
  have hn : ∀ j, ∃ b, y j b ≠ 0 := by
    intro j
    by_contra! h
    exact hy j (funext h)
  choose b hb using hn
  let P := fun (f : ∀ j, τ j → ℂ) => ∏ j ∈ Finset.univ.erase k, f j (b j)
  have hP : P y ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hb j)
  have hu (f : ∀ j, τ j → ℂ) (a : τ k) :
      (∏ j, f j (Function.update b k a j)) = f k a * P f := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hh (a : τ k) : x k a * P x = t * (y k a * P y) := by
    have h := he (Function.update b k a)
    rwa [hu, hu] at h
  have hx : P x ≠ 0 := by
    intro h
    have h' := hh (b k)
    rw [h, mul_zero] at h'
    exact mul_ne_zero ht (mul_ne_zero (hb k) hP) h'.symm
  refine ⟨t * P y / P x, div_ne_zero (mul_ne_zero ht hP) hx, funext fun a => ?_⟩
  change x k a = (t * P y / P x) * y k a
  rw [div_mul_eq_mul_div, eq_div_iff hx, hh]
  ring

theorem factors_of_joined (x y : ∀ j, Copies ι (α j) (β j)) (hy : ∀ j, y j ≠ 0)
    (t : ℂ) (ht : t ≠ 0) (he : joined x = t • joined y) (k : J) :
    ∃ u : ℂ, u ≠ 0 ∧ x k = u • y k := by
  let f := fun j => Function.uncurry (x j)
  let g := fun j => Function.uncurry (y j)
  have hn : ∀ j, g j ≠ 0 := fun j h => hy j (funext fun a => funext fun b => congrFun h (a, b))
  have hh (b : ∀ j, β j × (α j → ι)) : ∏ j, f j (b j) = t * ∏ j, g j (b j) :=
    congrFun (congrFun he (fun j => (b j).1)) (fun k => (b k.1).2 k.2)
  obtain ⟨u, hu, he'⟩ := factors_of_product f g hn t ht hh k
  exact ⟨u, hu, funext fun a => funext fun b => congrFun he' (a, b)⟩

end ZilberPink.OrbitDescent
