import ZilberPink.CMSubstitution

/-!
# A bounded remainder after the simple pole at infinity
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

def mainPart (z : ℂ) : ℂ := (Q 1 z ^ 2)⁻¹

theorem Q_one_neg (z : ℂ) : Q 1 (z+1) = -(Q 1 z) := by
  have he (x) : Q 1 x = nome x := by simpa using Q_pow Nat.zero_lt_one x
  rw [he,he,nome_add_one]

theorem mainPart_norm (z : ℂ) : ‖mainPart z‖ = Real.exp (2*Real.pi*z.im) := by
  rw [mainPart,norm_inv,Q,← Complex.exp_nat_mul,Complex.norm_exp,← Real.exp_neg]
  congr 1
  simp [Complex.mul_im,Complex.mul_re]
  ring

/-- A possible half-integral pole would change sign under translation.
The translated limit has to equal the original limit. -/
theorem remainder_limit : ∃ c : ℂ, Tendsto (fun z => J z - mainPart z) cusp (𝓝 c) := by
  let f := fun z => J z - mainPart z
  have hk : Term (Q 1) 2 mainPart 1 :=
    Term.of_eq (Expansion.const O.one_mem) tendsto_const_nhds
      (.of_forall fun z => by simp [cleared,mainPart,Q_ne])
  have hr : Term (Q 1) (1+1) f 0 := by
    simpa only [sub_self] using (generator Nat.zero_lt_one).leading.sub hk
  have ht := hr.lower (Q_ne _)
  obtain ⟨c,_,hc⟩ := ht.coeff
  have hs : Tendsto (fun z : ℂ => z+1) cusp cusp := tendsto_comap_iff.mpr (by
    simpa [Function.comp_def] using im_cusp)
  have he : (fun z => -cleared (Q 1) 1 f z) =ᶠ[cusp] cleared (Q 1) 1 f ∘ (fun z => z+1) := by
    filter_upwards [cusp_pos] with z hz
    simp only [Function.comp_apply,cleared,f,mainPart,Q_one_neg,modular_J.shift z hz,neg_sq,pow_one,neg_mul]
  have hzero : c = 0 := by
    have hh := tendsto_nhds_unique (hc.neg.congr' he) (hc.comp hs)
    linear_combination -hh / 2
  rw [hzero] at hc
  have hh : Term (Q 1) (0+1) f 0 := ⟨ht,hc⟩
  obtain ⟨d,_,hd⟩ := (hh.lower (Q_ne _)).coeff
  exact ⟨d,hd.congr' (.of_forall fun _ => by simp [cleared,f])⟩

end Delta
end
end ZilberPink.Legendre
