import ZilberPink.KummerTarget

/-!
# Rounding two real targets in the same polynomial basis

We use Gaussian integers so that every embedding
preserves the sizes of the rounded coefficients.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section

variable {m : ℕ} {f g : Polynomial ℤ}

abbrev mix (a b : Polynomial ℝ) := lifted a + C Complex.I * lifted b

theorem mix_degree (a b : Polynomial ℝ) : (mix a b).natDegree ≤ max a.natDegree b.natDegree :=
  (natDegree_add_le _ _).trans (max_le_max natDegree_map_le ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem mix_bound {a b : Polynomial ℝ} (ha : ∀ i, |a.coeff i| ≤ 1) (hb : ∀ i, |b.coeff i| ≤ 1) (i : ℕ) :
    ‖(mix a b).coeff i‖ ≤ 2 := by
  rw [mix,coeff_add,coeff_C_mul,coeff_map,coeff_map]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  change ‖(a.coeff i : ℂ)‖ + ‖(b.coeff i : ℂ)‖ ≤ 2
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [ha i,hb i]

theorem exists_mixed {p s : Polynomial ℝ} (hc : IsCoprime (realPoly f) (realPoly g)) (hg : g.natDegree ≠ 0)
    (hm : f.natDegree+g.natDegree < m) (hp : p.natDegree < m) (hs : s.natDegree < m) :
    ∃ (q r : Polynomial ℤ) (a b : Polynomial ℂ), q.natDegree < m ∧ r.natDegree < m ∧
      a.natDegree + f.natDegree < m ∧ b.natDegree + g.natDegree < m ∧
      (∀ i, ‖a.coeff i‖ ≤ 2) ∧ (∀ i, ‖b.coeff i‖ ≤ 2) ∧
      poly q + C Complex.I*poly r = mix p s + a*poly f + b*poly g := by
  obtain ⟨q,a,b,hq,ha,hb,ha',hb',he⟩ := exists_integral_combination hc hg hm hp
  obtain ⟨r,u,v,hr,hu,hv,hu',hv',he'⟩ := exists_integral_combination hc hg hm hs
  refine ⟨q,r,mix a u,mix b v,hq,hr,?_,?_,mix_bound ha' hu',mix_bound hb' hv',?_⟩
  · have := mix_degree a u; omega
  · have := mix_degree b v; omega
  rw [← realPoly_map q,← realPoly_map r,he,he']
  simp only [mix,lifted,Polynomial.map_add,Polynomial.map_mul,realPoly_map]
  ring

private theorem divide_target {k : ℕ} (hk : 0 < k) (S : Polynomial ℝ) : C (k:ℂ)^2 * lifted (C ((k:ℝ)^2)⁻¹*S) = lifted S := by
    let D := (k:ℝ)^2
    have hD : D ≠ 0 := by unfold D; positivity
    have he : C D * (C D⁻¹*S) = S := by rw [← mul_assoc,← C_mul,mul_inv_cancel₀ hD,C_1,one_mul]
    have he' := congrArg lifted he
    simpa only [lifted,D,Polynomial.map_mul,Polynomial.map_C,map_pow,map_natCast,Polynomial.map_pow,Polynomial.map_natCast] using he'

theorem exists_two_targets {t : ℂ} {m : ℕ} (hm : 0 < m) (B : ℝ) (c : ℂ) {k : ℕ} (hk : 0 < k) :
    ∃ p s : Polynomial ℝ, p.natDegree < m+2 ∧ s.natDegree < m+2 ∧
      X^(m+2) + (C c + C (k:ℂ)^2*mix p s) = lifted (quad t)*X^m - C (B:ℂ)*lifted (quad t) := by
  let v := C (-2*t.re)*X + C (‖t‖^2)
  let R := v*X^m - C B * quad t - C c.re
  let D := (k:ℝ)^2
  let p := C D⁻¹ * R
  let s := C D⁻¹ * C (-c.im)
  have hv : v.natDegree ≤ 1 := by unfold v; compute_degree!
  have hp : p.natDegree < m+2 := by
    have h₀ : (v*X^m).natDegree ≤ 1 + m := natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have h₁ := (natDegree_C_mul_le B (quad t)).trans (quad_degree t)
    refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_sub_le _ _).trans_lt (max_lt ?_ (by simp)))
    exact (natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by omega))
  refine ⟨p,s,hp,(natDegree_C_mul_le _ _).trans_lt (by simp),?_⟩
  rw [mix,mul_add,mul_left_comm _ (C Complex.I),divide_target hk R,divide_target hk (C (-c.im))]
  have he : C c = C (c.re:ℂ) + C (c.im:ℂ)*C Complex.I := by
    rw [← C_mul,← C_add,Complex.re_add_im]
  rw [he,pow_add]
  simp only [R,lifted,show quad t = X^2 + v from rfl,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_neg,map_neg]
  simp only [Complex.coe_algebraMap]
  ring

end
end ZilberPink.Precision.LineApprox.LocalPacket
