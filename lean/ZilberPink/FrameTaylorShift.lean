import ZilberPink.FrameTaylorConvolution

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

variable {I : Type} {d : ℕ}

private theorem coeff_shifted (s c : ℂ) (m k : ℕ) :
    coeff (fun t => (s+t)^m * c) k = (m.choose k:ℂ)*s^(m-k)*c := by
  unfold coeff
  rw [iteratedDeriv_mul_const_field,iteratedDeriv_comp_const_add k (fun t => t^m) s]
  simp only [add_zero,iteratedDeriv_pow,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hk : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

theorem polynomial_analytic (v : Modes I d → ℂ) (i : I) (s : ℂ) :
    AnalyticAt ℂ (fun t => polynomial v (s+t) i) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ => ((analyticAt_const.add analyticAt_id).pow _).mul analyticAt_const

theorem read_polynomial (v : Modes I d → ℂ) : read d (polynomial v) = v := by
  funext ⟨k,i⟩
  unfold read polynomial
  change coeff (fun t => ∑ j : Fin d, t^j.val*v (j,i)) k = _
  rw [coeff_sum _ _ (fun j _ => (analyticAt_id.pow j.val).mul analyticAt_const)]
  rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
  · simp only [coeff,iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero,ite_true]
    field_simp [k.val.factorial_ne_zero]
  have hn : k.val ≠ j.val := fun h => hj (Fin.ext h.symm)
  simp only [coeff,iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero,if_neg hn,Nat.cast_zero,zero_mul,zero_div]

theorem shift_read [Fintype I] [DecidableEq I] (p q : ℂ) (v : Modes I d → ℂ) (h : ℕ) :
    (shift I p q d h).mulVec v = read h (fun t => polynomial v ((q-p)+t)) := by
  funext ⟨k,i⟩
  change (∑ j : Fin d × I, shift I p q d h (k,i) j * v j) =
    coeff (fun t => ∑ j : Fin d, ((q-p)+t)^j.val*v (j,i)) k
  rw [Fintype.sum_prod_type,coeff_sum _ _
    (fun j _ => ((analyticAt_const.add analyticAt_id).pow j.val).mul analyticAt_const)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_shifted]
  simp [shift]

/-- Both truncations in functional form. The output is indexed by
powers of z-p, using flat coordinates of the second lift. -/
theorem transport_read [Fintype I] [DecidableEq I] (p q : ℂ) (A B : ℂ → Matrix I I ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (v : Modes I d → ℂ) (h : ℕ) :
    let V := read d (fun z => (A z).mulVec (polynomial v z))
    let W := read h (fun z => (B z).mulVec (polynomial V ((q-p)+z)))
    (transport p q (fun k i j => coeff (fun t => A t i j) k)
      (fun k i j => coeff (fun t => B t i j) k) d h).mulVec v =
      read d (fun z => polynomial W ((p-q)+z)) := by
  have hv (i) : AnalyticAt ℂ (fun t => polynomial v t i) 0 := by
    simpa using polynomial_analytic v i 0
  have he := series_read A (polynomial v) ha hv d
  rw [read_polynomial] at he
  dsimp only
  rw [transport,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,
    shift_read p q,series_read B _ hb (fun i => polynomial_analytic _ i _),shift_read]

end
end ZilberPink.FrameTaylor
