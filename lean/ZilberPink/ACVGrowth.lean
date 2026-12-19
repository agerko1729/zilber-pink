import ZilberPink.ACVDilation

/-! # Exponential decay dominates every rescaling of the frame -/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Matrix HodgeMinors Module
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

theorem negative_power {k : ℤ} (hk : k < 0) :
    Tendsto (fun n => (radius n:ℂ)^k) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, k = -((d+1:ℕ):ℤ) := ⟨(-k-1).toNat,by omega⟩
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp radius_large)
  simpa only [hd,Function.comp_apply,_root_.zpow_neg,zpow_natCast,Complex.ofReal_inv,Complex.ofReal_zero,inv_pow,
    zero_pow (Nat.succ_ne_zero d)] using h.pow (d+1)

theorem axis_decay (k : ℤ) : Tendsto (fun n => (radius n:ℂ)^k * axis n) atTop (𝓝 0) := by
  have h : LogPolynomial.Growth atTop axis vertical := by
    refine (LogPolynomial.Growth.of_upper_halfplane (B := 1) (show 0 < 2 * Real.pi by positivity)
      (axis_zero.mono_right nhdsWithin_le_nhds) ?_ (Eventually.of_forall fun n => by simp)).1
    exact Eventually.of_forall fun n => by simp [axis,turn]
  let m := k.toNat+1
  have hm : k - (2*m:ℕ) < 0 := by unfold m; omega
  have ht := ((negative_power hm).mul (h.small m)).mul_const (Complex.I^m)⁻¹
  rw [zero_mul,zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [vertical,height,Complex.ofReal_pow,mul_pow,← pow_mul,← zpow_natCast]
  have hi := pow_ne_zero m Complex.I_ne_zero
  calc
    _ = ((radius n:ℂ)^(k-(2*m:ℕ)) * (radius n:ℂ)^((2*m:ℕ):ℤ)) * axis n *
          (Complex.I^m * (Complex.I^m)⁻¹) := by ring
    _ = _ := by rw [← zpow_add₀ (radius_ne n),sub_add_cancel,mul_inv_cancel₀ hi,mul_one]

theorem tendsto_action {α : Type*} {l : Filter α} {r : ℕ} {u : Vec r} {v : α → Vec r}
    {M : Mat r} {A : α → Mat r} (hA : Tendsto A l (𝓝 M)) (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun n => (A n).mulVec (v n)) l (𝓝 (M.mulVec u)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [mulVec,dotProduct]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j).mul (tendsto_pi_nhds.mp hv j)

namespace Chains

variable {r : ℕ} {N : Mat r} (D : Chains N) {α : Type*} {l : Filter α}

theorem tendsto_coord {u : Vec r} {v : α → Vec r}
    (h : ∀ s, Tendsto (fun n => D.B.coord s (v n)) l (𝓝 (D.B.coord s u))) : Tendsto v l (𝓝 u) := by
  have hh := tendsto_finsetSum Finset.univ fun s _ => (h s).smul_const (D.B s)
  simpa only [Basis.coord_apply,D.B.sum_repr] using hh

theorem tendsto_matrix {A : Mat r} {F : α → Mat r}
    (h : ∀ s, Tendsto (fun n => (F n).mulVec (D.B s)) l (𝓝 (A.mulVec (D.B s)))) : Tendsto F l (𝓝 A) := by
  have he (v : Vec r) : Tendsto (fun n => (F n).mulVec v) l (𝓝 (A.mulVec v)) := by
    rw [← D.B.sum_repr v]
    simp only [mulVec_sum,mulVec_smul]
    exact tendsto_finsetSum _ fun s _ => (h s).const_smul _
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa only [mulVec_single_one,col_apply] using tendsto_pi_nhds.mp (he (Pi.single j 1)) i

end Chains
end
end ZilberPink.Coordinates.WeightEstimate
