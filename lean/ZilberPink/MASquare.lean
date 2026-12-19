import ZilberPink.Twist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Separation.Connected

/-!
# Tensor squares and even total weight

The tensor action commutes with squaring. Every diagonal
word survives projection to even total weight, so equality
after projection still determines each coordinate up to sign.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ}

def square (v : Word r m k → ℂ) : Word r m (k + k) → ℂ :=
  fun i => v (i ∘ Fin.castAdd k) * v (i ∘ Fin.natAdd k)

@[simp] theorem square_append (v : Word r m k → ℂ) (i j : Word r m k) :
    square v (Fin.append i j) = v i * v j := by
  simp only [square, Function.comp_def, Fin.append_left, Fin.append_right]

private theorem rho_split (A : Mat r) (s : Word r m (k + k)) (i j : Word r m k) :
    rho m (k + k) A s (Fin.append i j) =
      rho m k A (s ∘ Fin.castAdd k) i * rho m k A (s ∘ Fin.natAdd k) j := by
  unfold rho Plucker.power
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply]

theorem rho_square (A : Mat r) (v : Word r m k → ℂ) :
    (rho m (k + k) A).mulVec (square v) = square ((rho m k A).mulVec v) := by
  funext s
  change (∑ t, rho m (k + k) A s t * square v t) =
    (∑ i, rho m k A (s ∘ Fin.castAdd k) i * v i) * (∑ j, rho m k A (s ∘ Fin.natAdd k) j * v j)
  rw [← Equiv.sum_comp (Fin.appendEquiv k k), Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change rho m (k + k) A s (Fin.append i j) * square v (Fin.append i j) = _
  rw [rho_split, square_append]
  ring

theorem rep_proj_square (w : ℤ) (A : Mat r) (v : Word r m k → ℂ) :
    (Twist.rep m (k + k) w A).mulVec (Twist.proj m (k + k) w (square v)) =
      Twist.proj m (k + k) w (square ((rho m k A).mulVec v)) := by
  rw [Twist.rep_mulVec, rho_square]

theorem eq_or_neg_of_proj_square {w : ℤ} {u v : Word r m k → ℂ}
    (h : Twist.proj m (k + k) w (square u) = Twist.proj m (k + k) w (square v))
    (i : Word r m k) : u i = v i ∨ u i = -v i := by
  have hd : degree (Fin.append i i) = degree i + degree i := by
    unfold degree
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have he : (degree (Fin.append i i) : ℤ) * w % 2 = 0 := by
    rw [hd, Nat.cast_add, add_mul]
    omega
  obtain ⟨j, hj⟩ := (Twist.mem_range_idx m (k + k) w).mpr he
  have hk := congrFun h j
  simp only [Twist.proj, Function.comp_apply, hj, square_append] at hk
  exact mul_self_eq_mul_self_iff.mp hk

theorem finite_proj_square_fiber (w : ℤ) (v : Word r m k → ℂ) :
    {u | Twist.proj m (k + k) w (square u) = Twist.proj m (k + k) w (square v)}.Finite := by
  have hf (i : Word r m k) : ({v i, -v i} : Set ℂ).Finite := Set.toFinite _
  apply (Set.Finite.pi' hf).subset
  intro u hu i
  exact eq_or_neg_of_proj_square hu i

theorem constant_of_proj_square {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → Word r m k → ℂ} (hf : ContinuousOn f S)
    {w : ℤ} {v : Word r m k → ℂ} (he : ∀ t ∈ S, Twist.proj m (k + k) w (square (f t)) =
      Twist.proj m (k + k) w (square v)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hfin : (f '' S).Finite := (finite_proj_square_fiber w v).subset (by
    rintro _ ⟨t, ht, rfl⟩
    exact he t ht)
  by_contra hn
  exact (hS.image f hf).infinite_of_nontrivial ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hn⟩ hfin

end ZilberPink.Coordinates.Tensor
