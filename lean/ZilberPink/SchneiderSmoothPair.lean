import ZilberPink.SchneiderResultant
import ZilberPink.SchneiderDegrees
import ZilberPink.SchneiderOperator

/-!
# A transverse point on an irreducible polynomial relation
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

open Polynomial.Bivariate

private theorem misses {P R : Bivar} (hi : Irreducible P) (hp : 0 < P.natDegree) (hs : ¬ P ∣ R) :
    ∃ x y, value P x y = 0 ∧ value R x y ≠ 0 := by
  have hne := resultant_nonzero hi hp hs
  let T := P.leadingCoeff * P.resultant R
  have he : ∃ y, T.eval y ≠ 0 := by
    by_contra! h
    have : T = 0 := Polynomial.funext fun y => (h y).trans eval_zero.symm
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero) hne this
  obtain ⟨y,hy⟩ := he
  unfold T at hy
  rw [eval_mul,mul_ne_zero_iff] at hy
  let p := P.map (evalRingHom y)
  have h₁ : p.coeff P.natDegree ≠ 0 := by unfold p; rw [coeff_map]; exact hy.1
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (hp.trans_le (le_natDegree_of_ne_zero h₁)).ne')
  have h₂ : value P x y = 0 := by rw [value,eval₂_eq_eval_map]; exact hx
  refine ⟨x,y,h₂,fun hh => ?_⟩
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P R le_rfl le_rfl (.inl hp.ne')
  have h₃ := congrArg (fun S => value S x y) he
  simp only [value_add,value_mul,h₂,hh,zero_mul,zero_add] at h₃
  exact hy.2 ((eval₂_C _ _).symm.trans h₃.symm)

theorem smooth_pair {A : Polynomial ℂ} (ha : A ≠ 0) {P : Bivar} (hi : Irreducible P)
    (hp : 0 < P.natDegree) (hq : 0 < innerDegree P) :
    ∃ x y, value P x y = 0 ∧ value P.derivative x y ≠ 0 ∧ A.eval x ≠ 0 := by
  have hd : ¬ P ∣ P.derivative := by
    have hn : P.derivative ≠ 0 := fun h => hp.ne' (natDegree_eq_zero_of_derivative_eq_zero h)
    exact fun h => (natDegree_derivative_lt hp.ne').not_ge (natDegree_le_of_dvd h hn)
  have he : ¬ P ∣ A.map C := by
    intro h
    have h' := map_dvd swap h
    rw [swap_map_C] at h'
    have hn := natDegree_le_of_dvd h' (C_ne_zero.mpr ha)
    rw [degree_swap,natDegree_C] at hn
    exact hq.not_ge hn
  obtain ⟨x,y,hx,hh⟩ := misses hi hp (R:=P.derivative*A.map C)
    (fun h => (hi.prime.dvd_mul.mp h).elim hd he)
  have ht : (evalRingHom y).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  have hv : value (A.map C) x y = A.eval x := by rw [value,eval₂_map,ht]; rfl
  rw [value_mul,hv,mul_ne_zero_iff] at hh
  exact ⟨x,y,hx,hh⟩

end
end ZilberPink.Schneider
