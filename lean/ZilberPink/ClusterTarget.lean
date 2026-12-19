import ZilberPink.LocalPacketTarget

/-!
# Rounding arbitrary monic complex targets

The whole lower part can be prescribed modulo a
positive rational integer. The error lies in the
basis of multiples of the two given polynomials.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

private theorem split_complex {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree < m) :
    ∃ a b : Polynomial ℝ, a.natDegree < m ∧ b.natDegree < m ∧ mix a b = p := by
  let a := ofFn m (fun i => (p.coeff i).re)
  let b := ofFn m (fun i => (p.coeff i).im)
  have ha : a.natDegree < m := ofFn_natDegree_lt (by omega) _
  have hb : b.natDegree < m := ofFn_natDegree_lt (by omega) _
  have hh := (mix_degree a b).trans_lt (max_lt ha hb)
  refine ⟨a,b,ha,hb,?_⟩
  ext i
  rcases lt_or_ge i m with hi|hi
  · rw [mix,coeff_add,coeff_C_mul,coeff_map,coeff_map,show a.coeff i = (p.coeff i).re from ofFn_coeff_eq_val_of_lt _ hi,
      show b.coeff i = (p.coeff i).im from ofFn_coeff_eq_val_of_lt _ hi,mul_comm]
    exact Complex.re_add_im _
  rw [coeff_eq_zero_of_natDegree_lt (hh.trans_le hi),coeff_eq_zero_of_natDegree_lt (hp.trans_le hi)]

variable {E : Type} [Field E] {m k : ℕ} {f g : Polynomial ℤ} {J c : 𝓞 E}

theorem round_lower (φ : 𝓞 E →+* ℂ) (hJ : φ J = Complex.I)
    (hc : IsCoprime (realPoly f) (realPoly g)) (hg : g.natDegree ≠ 0) (hm : f.natDegree+g.natDegree < m)
    (hk : 0 < k) (Q : Polynomial ℂ) (hQ : Q.natDegree < m) :
    ∃ (q r : Polynomial ℤ) (a b : Polynomial ℂ), (gaussianPoly J q r).natDegree < m ∧
      a.natDegree < m ∧ b.natDegree < m ∧
      (∀ i, ‖a.coeff i‖ ≤ 2*(k:ℝ)^2) ∧ (∀ i, ‖b.coeff i‖ ≤ 2*(k:ℝ)^2) ∧
      (perturb m c k (gaussianPoly J q r)).map φ = X^m + Q + (a*poly f+b*poly g) := by
  let D := (k:ℂ)^2
  have hD : D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne')
  let p := C D⁻¹ * (Q - C (φ c))
  have hp : p.natDegree < m := (natDegree_C_mul_le _ _).trans_lt
    ((natDegree_sub_le _ _).trans_lt (max_lt hQ (by simp; omega)))
  obtain ⟨u,v,hu,hv,he⟩ := split_complex hp
  obtain ⟨q,r,a,b,hq,hr,ha,hb,ha',hb',h⟩ := exists_mixed hc hg hm hu hv
  have he' : C D * mix u v = Q-C (φ c) := by
    rw [he,show p = C D⁻¹ * (Q - C (φ c)) from rfl,← mul_assoc,← C_mul,mul_inv_cancel₀ hD,C_1,one_mul]
  have bound (a : Polynomial ℂ) (ha : ∀ i, ‖a.coeff i‖ ≤ 2) (i : ℕ) : ‖(C D*a).coeff i‖ ≤ 2*(k:ℝ)^2 := by
    rw [coeff_C_mul,norm_mul,show D=(k:ℂ)^2 from rfl,norm_pow,Complex.norm_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
  refine ⟨q,r,C D*a,C D*b,(gaussianPoly_degree _ _ _).trans_lt (max_lt hq hr),
    (natDegree_C_mul_le _ _).trans_lt (by omega),(natDegree_C_mul_le _ _).trans_lt (by omega),
    bound a ha',bound b hb',?_⟩
  rw [perturb_map,gaussianPoly_map,hJ,← C_pow,h,mul_add,mul_add,he']
  unfold D
  ring

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
