import ZilberPink.ACDFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A one-parameter action on the weight filtration

Knowing the derivative at zero suffices to identify the action on
the vectors at and below weight zero with the truncated exponential.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Filter
open scoped Topology

variable {I : Type} (D : Model I)

theorem nilpotent_on_weight {u : Space I} (hu : u ∈ D.W) : (D.N ^ (D.d+1)) u = 0 := by
  have h (j : ℕ) (hj : j ≤ D.d) : D.J j ((D.N ^ (j+1)) u) = 0 := by
    induction j with
    | zero => simpa only [zero_add,pow_one] using D.first _ hu
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact D.lowers j hj _ (ih (Nat.le_of_succ_le hj))
  exact D.last ((h D.d le_rfl).trans (map_zero _).symm)

private noncomputable def part (j : ℕ) (u : Space I) (z : ℂ) : Space I :=
  ∑ k ∈ Finset.range j, (z ^ k / (k.factorial : ℂ)) • (D.N ^ k) u

private theorem part_succ (j : ℕ) (u : Space I) (z : ℂ) :
    D.part (j+1) u z = D.part j u z + (z ^ j / (j.factorial : ℂ)) • (D.N ^ j) u := by
  simp only [part,Finset.sum_range_succ]

private theorem part_zero (j : ℕ) (u : Space I) : D.part (j+1) u 0 = u := by
  induction j with
  | zero => simp [part]
  | succ j ih => rw [D.part_succ,ih,zero_pow (Nat.succ_ne_zero _),zero_div,zero_smul,add_zero]

variable [Fintype I]

private theorem part_deriv (j : ℕ) (u : Space I) (z : ℂ) :
    HasDerivAt (D.part (j+1) u) (D.part j (D.N u) z) z := by
  induction j with
  | zero =>
    have he : D.part 1 u = fun _ => u := by funext t; simp [part]
    simpa only [zero_add,he,show D.part 0 (D.N u) z = 0 from rfl] using hasDerivAt_const z u
  | succ j ih =>
    have ha : HasDerivAt (fun t : ℂ => t ^ (j+1) / ((j+1).factorial : ℂ)) (z ^ j / (j.factorial : ℂ)) z := by
      have h := (hasDerivAt_pow (j+1) z).div_const ((j+1).factorial : ℂ)
      rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
        mul_div_mul_left _ _ (by exact_mod_cast Nat.succ_ne_zero j)] at h
      simpa only [Nat.factorial_succ,Nat.cast_mul] using h
    have he := ih.add (ha.smul_const ((D.N ^ (j+1)) u))
    rw [D.part_succ j (D.N u),← Module.End.mul_apply,← pow_succ]
    exact he.congr_of_eventuallyEq (Eventually.of_forall fun t => D.part_succ (j+1) u t)

theorem flow_eq_action (A : ℂ → Space I →ₗ[ℂ] Space I)
    (h₀ : ∀ u, A 0 u = u) (hh : ∀ z w u, A (z+w) u = A z (A w u))
    (hd : ∀ u, HasDerivAt (fun z => A z u) (D.N u) 0)
    (u : Space I) (hu : u ∈ D.W) (z : ℂ) : D.flow D.d z u = A z u := by
  have ht (v : Space I) (t : ℂ) : HasDerivAt (fun z => A z v) (A t (D.N v)) t := by
    let L := LinearMap.toContinuousLinearMap (A t)
    have h := L.hasFDerivAt.comp_hasDerivAt 0 (hd v)
    have h' : HasDerivAt (fun z => A (t + z) v) (A t (D.N v)) 0 :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun z => hh t z v)
    have hg := h'.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    simpa only [one_smul,Function.comp_def,id_eq,add_sub_cancel] using hg
  have he (j : ℕ) (a : Space I) (hj : (D.N ^ j) a = 0) : ∀ z, D.part j a z = A z a := by
    induction j generalizing a with
    | zero =>
      have ha : a = 0 := by simpa using hj
      simp [part,ha]
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply] at hj
      have hs (t : ℂ) : HasDerivAt (fun z => D.part (j+1) a z - A z a) 0 t := by
        have h := (D.part_deriv j a t).sub (ht a t)
        rw [ih _ hj,sub_self] at h
        exact h
      intro z
      have hx := is_const_of_deriv_eq_zero (fun t => (hs t).differentiableAt) (fun t => (hs t).deriv) z 0
      rwa [D.part_zero,h₀,sub_self,sub_eq_zero] at hx
  apply he (D.d+2) u _ z
  rw [show D.d+2 = (D.d+1)+1 by omega,pow_succ',Module.End.mul_apply,D.nilpotent_on_weight hu,map_zero]

end ZilberPink.Coordinates.WeightDescent.Model
