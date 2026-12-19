import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation over a ring containing the rationals
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

variable {d : ℕ}

def node (i : Fin (d+1)) : ℚ := i.val

theorem node_inj : Function.Injective (node (d:=d)) := fun _ _ h => Fin.ext (Nat.cast_injective h)

variable {R : Type} [CommRing R] (c : ℚ →+* R) (f : Fin (d+1) → R)

def interpolate : Polynomial R :=
  ∑ i, C (f i) * (Lagrange.basis Finset.univ node i).map c

theorem degree_interpolate : (interpolate c f).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
  rw [Lagrange.natDegree_basis node_inj.injOn hi,Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]

theorem eval_interpolate (i) : (interpolate c f).eval (c (node i)) = f i := by
  simp only [interpolate,eval_finsetSum,eval_mul,eval_C,eval_map,eval₂_at_apply]
  rw [Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self node_inj.injOn (Finset.mem_univ i),map_one,mul_one]
  · intro j _ hj
    rw [Lagrange.eval_basis_of_ne hj (Finset.mem_univ i),map_zero,mul_zero]
  · simp

theorem map_interpolate {S : Type} [CommRing S] [IsDomain S] (φ : R →+* S)
    (p : Polynomial S) (hp : p.natDegree ≤ d)
    (h : ∀ j, φ (f j) = p.eval (φ (c (node j)))) :
    (interpolate c f).map φ = p := by
  have hi : Function.Injective (fun i : Fin (d+1) => φ (c (node i))) :=
    (φ.comp c).injective.comp node_inj
  have hd (q : Polynomial S) (hq : q.natDegree ≤ d) : q.degree < (Finset.univ : Finset (Fin (d+1))).card :=
    (degree_le_of_natDegree_le hq).trans_lt (by simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_lt,Nat.lt_add_one])
  refine eq_of_degrees_lt_of_eval_index_eq Finset.univ hi.injOn
    (hd _ (natDegree_map_le.trans (degree_interpolate c f))) (hd p hp) (fun j _ => ?_)
  rw [eval_map,eval₂_at_apply,eval_interpolate,h]

end
end ZilberPink.BoxHilbert
