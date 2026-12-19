import ZilberPink.ACDFlow
import ZilberPink.ACALeading

/-!
# The error from the varying untwisted filtration

Polynomial growth of a vector suffices for this step. The disk
parameter goes to zero faster than every power of the auxiliary
variable. Only differentiability of the filtration test is used.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Set Filter LogPolynomial
open scoped Topology

variable {I α : Type} [Fintype I] (D : Model I) {l : Filter α}
    {u : α → Space I} {z t : α → ℂ} {m n : ℕ} {C : ℝ}

theorem flow_small (m : ℕ) (h : Growth l t z) (hu : ∀ᶠ x in l, ‖u x‖ ≤ C * ‖z x‖^n) :
    Tendsto (fun x => t x • D.flow m (z x) (u x)) l (𝓝 0) := by
  have hl (k : ℕ) : Tendsto (fun x => (t x * z x ^ k) • u x) l (𝓝 0) := by
    have hz : Tendsto (fun x => C * ‖t x * z x ^ (k+n)‖) l (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using (h.small (k+n)).norm.const_mul C
    apply squeeze_zero_norm' _ hz
    filter_upwards [hu] with x hx
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq ?_
    rw [norm_mul,norm_pow,norm_mul,norm_pow,pow_add]
    ring
  have hk (k : ℕ) : Tendsto (fun x => t x • ((z x ^ k / (k.factorial : ℂ)) • (D.N ^ k) (u x))) l (𝓝 0) := by
    have hN := ((D.N ^ k).continuous_of_finiteDimensional.tendsto 0).comp (hl k)
    have hh := hN.const_smul (k.factorial : ℂ)⁻¹
    rw [map_zero,smul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply,map_smul,smul_smul,div_eq_mul_inv]
    congr 1
    ring
  simpa only [flow,Finset.smul_sum,Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (m+2)) (fun k _ => hk k)

theorem limit_test {F : ℂ → (Space I →L[ℂ] Space I)} (hF : DifferentiableAt ℂ F 0)
    (h : Growth l t z) (hu : ∀ᶠ x in l, ‖u x‖ ≤ C * ‖z x‖^n)
    (he : ∀ᶠ x in l, F (t x) (D.flow m (z x) (u x)) = 0) :
    Tendsto (fun x => F 0 (D.flow m (z x) (u x))) l (𝓝 0) := by
  have ht := (continuousAt_dslope_same.mpr hF).tendsto.comp h.zero
  have hc : Continuous (fun p : (Space I →L[ℂ] Space I) × Space I => -p.1 p.2) := by fun_prop
  have ha := (hc.tendsto _).comp (ht.prodMk_nhds (D.flow_small m h hu))
  simp only [map_zero,neg_zero] at ha
  refine ha.congr' ?_
  filter_upwards [he] with x hx
  let y := D.flow m (z x) (u x)
  have hd : t x • dslope F 0 (t x) = F (t x) - F 0 := by simpa only [sub_zero] using sub_smul_dslope F 0 (t x)
  change -(dslope F 0 (t x)) (t x • y) = F 0 y
  change F (t x) y = 0 at hx
  rw [map_smul,← ContinuousLinearMap.smul_apply,hd,ContinuousLinearMap.sub_apply,hx,zero_sub,neg_neg]

theorem limit_tests {F : ℂ → (Space I →L[ℂ] Space I)} (hF : DifferentiableAt ℂ F 0)
    (hker : ∀ j ≤ D.d, (F 0).toLinearMap.ker ≤ (D.P j).ker)
    (h : Growth l t z) (hu : ∀ᶠ x in l, ‖u x‖ ≤ C * ‖z x‖^n)
    (he : ∀ᶠ x in l, F (t x) (D.flow m (z x) (u x)) = 0) (j : ℕ) (hj : j ≤ D.d) :
    Tendsto (fun x => D.P j (D.flow m (z x) (u x))) l (𝓝 0) := by
  let A := (F 0).toLinearMap
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := ((D.P j).comp g).exists_extend
  have hfac (x : Space I) : L (F 0 x) = D.P j x := by
    refine (LinearMap.congr_fun hL (A.rangeRestrict x)).trans ?_
    have he' : A (g (A.rangeRestrict x)) = A x := congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x))
    have hh : D.P j (g (A.rangeRestrict x) - x) = 0 := hker j hj (show A _ = 0 by rw [map_sub,he',sub_self])
    rwa [map_sub,sub_eq_zero] at hh
  have ht := (L.continuous_of_finiteDimensional.tendsto 0).comp (D.limit_test hF h hu he)
  simpa only [Function.comp_def,map_zero,hfac] using ht

end ZilberPink.Coordinates.WeightDescent.Model
