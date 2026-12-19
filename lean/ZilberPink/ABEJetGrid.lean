import ZilberPink.ABEJetOrder
import Mathlib.Combinatorics.Nullstellensatz

/-!
# A finite test for the order filtration

Directions come from the integer grid through any surjective
linear map. This allows the grid to be chosen before a basis
of the free tangent directions is fixed.
-/

namespace ZilberPink.Coordinates.Jets

open Filter MvPolynomial
open scoped Topology

variable {d m j : ℕ} {f : Vec d → ℂ}

def grid (v : Fin m → Fin j) : Vec m := fun i => (v i).val

private theorem zero_on_grid {q : MvPolynomial (Fin m) ℂ} (hq : q.totalDegree < j)
    (h : ∀ v : Fin m → Fin j, eval (grid v) q = 0) : q = 0 := by
  classical
  let e : Fin j ↪ ℂ := ⟨fun k => k.val,fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S := Finset.univ.map e
  have hc : S.card = j := by simp [S]
  apply eq_zero_of_eval_zero_at_prod_finset q (fun _ => S) (fun i => by
    rw [hc]
    exact (degreeOf_le_totalDegree q i).trans_lt hq)
  intro x hx
  have he (i) : ∃ k : Fin j, e k = x i := by
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp (hx i)
    exact ⟨k,hk⟩
  choose v hv using he
  rw [← show grid v = x from funext hv]
  exact h v

theorem vanishing_iff_grid (hf : AnalyticAt ℂ f 0) (L : Vec m →L[ℂ] Vec d) (hL : Function.Surjective L) :
    f ∈ vanishingGerms d j ↔
      ∀ k < j, ∀ v : Fin m → Fin j, iteratedDeriv k (fun z : ℂ => f (z • L (grid v))) 0 = 0 := by
  constructor
  · exact fun h k hk v => (vanishing_iff_lines hf).mp h k hk (L (grid v))
  intro h
  obtain ⟨p,hp⟩ := hf
  apply (vanishing_iff_taylor hp).mpr
  intro k hk w
  obtain ⟨q,hq,he⟩ := bounded_diagonal k ((p.compContinuousLinearMap L) k)
  change ∀ t, p k (fun _ => L t) = eval t q at he
  have hq' : q = 0 := by
    apply zero_on_grid (hq.trans_lt hk)
    intro v
    have hh := h k hk v
    rw [line_derivative hp,he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  obtain ⟨t,rfl⟩ := hL w
  rw [he,hq',map_zero]

end ZilberPink.Coordinates.Jets
