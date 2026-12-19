import ZilberPink.ACDModel

/-! # Expansion of the nilpotent action on successive quotients -/

namespace ZilberPink.Coordinates.WeightDescent.Model

variable {I : Type} (D : Model I) {a b : Space I} {j : ℕ}

/-- Truncated exponential through order `m+1`. -/
noncomputable def flow (m : ℕ) (z : ℂ) (x : Space I) : Space I :=
  ∑ k ∈ Finset.range (m+2), (z ^ k / (k.factorial : ℂ)) • (D.N ^ k) x

theorem test_eq (hj : j ≤ D.d) (he : D.J j a = D.J j b) : D.P j a = D.P j b := by
  have h := D.tests j hj (a-b) (by rw [map_sub,he,sub_self])
  rwa [map_sub,sub_eq_zero] at h

theorem lower_eq (hj : j < D.d) (he : D.J j a = D.J j b) :
    D.J (j+1) (D.N a) = D.J (j+1) (D.N b) := by
  have h := D.lowers j hj (a-b) (by rw [map_sub,he,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at h

theorem first_order (hj : j ≤ D.d) (h : D.J j (D.N (D.N a)) = 0) (m : ℕ) (z : ℂ) :
    D.P j (D.flow m z a) = D.P j (a + z • D.N a) := by
  have hk (k : ℕ) : D.J j ((D.N ^ (k+2)) a) = 0 := by
    induction k with
    | zero => simpa only [zero_add,pow_two,Module.End.mul_apply] using h
    | succ k ih =>
      rw [show k.succ+2 = (k+2)+1 by omega,pow_succ',Module.End.mul_apply]
      exact D.stable hj ih
  induction m with
  | zero => simp [flow,Finset.sum_range_succ]
  | succ m ih =>
    unfold flow
    rw [show m.succ+2 = (m+2)+1 by omega,Finset.sum_range_succ,map_add,map_smul,
      D.tests j hj _ (hk m),smul_zero,add_zero]
    exact ih

theorem zero_order (hj : j ≤ D.d) (h : D.J j (D.N a) = 0) (m : ℕ) (z : ℂ) :
    D.P j (D.flow m z a) = D.P j a := by
  rw [D.first_order hj (D.stable hj h),map_add,map_smul,D.tests j hj _ h,smul_zero,add_zero]

theorem next_order (hj : j < D.d) (he : D.J j a = D.J j b) (h : D.J j (D.N b) = 0)
    (m : ℕ) (z : ℂ) : D.P (j+1) (D.flow m z a) = D.P (j+1) (a + z • D.N b) := by
  have hn : D.J j (D.N a) = 0 := by
    have h' := D.stable hj.le (b := a - b) (by rw [map_sub,he,sub_self])
    rwa [map_sub,map_sub,h,sub_zero] at h'
  rw [D.first_order hj (D.lowers j hj _ hn),map_add,map_add,map_smul,map_smul,
    D.test_eq hj (D.lower_eq hj he)]

end ZilberPink.Coordinates.WeightDescent.Model
