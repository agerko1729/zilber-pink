import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Valuation.LocalSubring
import ZilberPink.CMFundamentalBound
import ZilberPink.Elliptic.Discriminant
import ZilberPink.FrameConjugateEmbeddings
import ZilberPink.LineApproxAbsolute

/-!
# Absolute values of Hecke discriminant multipliers

The invariant norm of a weight-twelve cusp form contains the
sixth power of the imaginary part. Its ratio at the two periods
controls the multiplier, including the determinant factor.
-/

namespace ZilberPink.Legendre.CM.Node

open Set Filter UpperHalfPlane MatrixGroups
open scoped Topology
noncomputable section

/-- Petersson norm of the discriminant. -/
def discSize (z : ℂ) : ℝ := ‖disc z‖ * z.im ^ 6

theorem discSize_pos {z : ℂ} (hz : 0 < z.im) : 0 < discSize z :=
  mul_pos (norm_pos_iff.mpr (disc_ne hz)) (pow_pos hz _)

theorem discSize_action (g : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) :
    discSize (frac g z) = discSize z := by
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  have hr := norm_ne_zero_iff.mpr (row_ne hg hz)
  rw [discSize,discSize,disc_action g hz,frac_im,←Complex.sq_norm,g.property]
  simp only [Int.cast_one,one_mul,norm_mul,norm_pow]
  field_simp

/-- Exact identity for periods anywhere in the upper half-plane. -/
theorem slash_size {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) :
    (A.det : ℝ)^6 * ‖slash A z‖ = discSize (frac A z) / discSize z := by
  have hr := norm_ne_zero_iff.mpr (row_ne hA hz)
  have hd := norm_ne_zero_iff.mpr (disc_ne hz)
  rw [slash,norm_div,norm_mul,norm_pow,discSize,discSize,frac_im,←Complex.sq_norm]
  field_simp

private theorem unit_limit : Tendsto (fun z => unit (q z)) cusp (𝓝 1) := by
  simpa only [Function.comp_def,unit_zero] using unit_analytic.continuousAt.tendsto.comp q_limit

theorem discSize_limit : Tendsto discSize cusp (𝓝 0) := by
  have he (z : ℂ) : ‖q z‖ = Real.exp (-(2*Real.pi)*z.im) := by
    rw [q,Delta.nome,←Complex.exp_nat_mul,Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(6:ℕ)) (2*Real.pi) (by positivity)).comp im_cusp
  have hk : Tendsto (fun z : ℂ => z.im^6 * ‖q z‖) cusp (𝓝 0) := by
    simpa only [Real.rpow_natCast,he,Function.comp_def] using h
  have ht := hk.mul unit_limit.norm
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [cusp_pos] with z hz
  rw [discSize,disc_eq hz,norm_mul]
  ring

theorem disc_mul_J_limit : Tendsto (fun z => disc z * Delta.J z) cusp (𝓝 1) := by
  have h : Tendsto (fun z => Q 1 z ^ 2 * Delta.J z) cusp (𝓝 1) :=
    (Delta.generator Nat.zero_lt_one).leading.limit
  have ht := h.mul unit_limit
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [cusp_pos] with z hz
  have he : Q 1 z ^ 2 = q z := by
    rw [q,←Delta.Q_pow Nat.zero_lt_one,pow_one]
  rw [disc_eq hz,he]
  ring

/-- Both bounds are uniform on the upper half-plane. -/
theorem discSize_bounds : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
    discSize z ≤ C ∧ (discSize z)⁻¹ ≤ C * (1 + ‖Delta.J z‖) := by
  let F := fun z : ℂ => max (discSize z) ((discSize z)⁻¹ / (1 + ‖Delta.J z‖))
  have hj (z : ℂ) : 0 < 1 + ‖Delta.J z‖ := by positivity
  have he : ∀ᶠ z in cusp, F z ≤ 2 := by
    have h := disc_mul_J_limit.norm.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < ‖(1:ℂ)‖))
    filter_upwards [discSize_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2)),
      im_cusp.eventually (eventually_ge_atTop 1),h] with z hd hi hn
    have hz := discSize_pos (zero_lt_one.trans_le hi)
    refine max_le hd.le ((div_le_iff₀ (hj z)).mpr ?_)
    rw [norm_mul] at hn
    have hD : ‖disc z‖ ≤ discSize z := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
    have hl := hn.trans_le (mul_le_mul_of_nonneg_right hD (norm_nonneg (Delta.J z)))
    rw [←one_div]
    apply (div_le_iff₀ hz).mpr
    nlinarith only [hl,hz]
  have ht : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty cusp := tendsto_comap_iff.mpr tendsto_comap
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp (ht.eventually he)
  have hc : Continuous (fun z : ℍ => F z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hd : ContinuousAt discSize (z:ℂ) := ((lift_analytic CuspForm.discriminant z.im_pos).continuousAt.norm).mul
      (Complex.continuous_im.continuousAt.pow 6)
    have hk : ContinuousAt F (z:ℂ) := hd.max ((hd.inv₀ (discSize_pos z.im_pos).ne').div
      (continuousAt_const.add (Delta.modular_J.analytic z z.im_pos).continuousAt.norm) (hj z).ne')
    exact hk.comp (show ContinuousAt (fun t : ℍ => (t : ℂ)) z by fun_prop)
  obtain ⟨D,hD⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain Y).bddAbove_image hc.continuousOn
  refine ⟨max 2 D,lt_of_lt_of_le (by norm_num) (le_max_left ..),fun z hz => ?_⟩
  let t : ℍ := ⟨z,hz⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd t
  have hF : F (↑(g • t)) = F z := by
    unfold F
    rw [Delta.modular_J.action g t,←frac_smul,discSize_action g t.im_pos]
  have hb : F z ≤ max 2 D := by
    rw [←hF]
    rcases le_total Y (g • t).im with h | h
    · exact (hY _ h).trans (le_max_left ..)
    exact (hD ⟨g • t,⟨hg,h⟩,rfl⟩).trans (le_max_right ..)
  exact ⟨(le_max_left ..).trans hb,(div_le_iff₀ (hj z)).mp ((le_max_right ..).trans hb)⟩

/-- Only one invariant value is needed in each direction. -/
theorem slash_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (A : MatZ) (z : ℂ), 0 < A.det → 0 < z.im →
    (A.det : ℝ)^6 * ‖slash A z‖ ≤ C * (1 + ‖Delta.J z‖) ∧
      ((A.det : ℝ)^6 * ‖slash A z‖)⁻¹ ≤ C * (1 + ‖Delta.J (frac A z)‖) := by
  obtain ⟨C,hC,h⟩ := discSize_bounds
  have hr {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
      discSize u / discSize v ≤ C * C * (1 + ‖Delta.J v‖) := by
    rw [div_eq_mul_inv,mul_assoc]
    exact mul_le_mul (h u hu).1 (h v hv).2 (inv_nonneg.mpr (discSize_pos hv).le) hC.le
  refine ⟨C*C,mul_pos hC hC,fun A z hA hz => ?_⟩
  rw [slash_size hA hz,inv_div]
  exact ⟨hr (frac_pos hA hz) hz,hr hz (frac_pos hA hz)⟩

end
end ZilberPink.Legendre.CM.Node

/-!
## Scaling bounds at finite places

Take the integral closure of the valuation subring in the complex
numbers. Its intersection with the number field is the original
valuation subring.
-/

namespace ZilberPink.Legendre.CM.Node

open NumberField
noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private def placeRing (v : FinitePlace K) : ValuationSubring K where
  carrier := {x | v x ≤ 1}
  zero_mem' := (map_zero v).trans_le zero_le_one
  one_mem' := (map_one v).le
  mul_mem' hx hy := (map_mul v _ _).trans_le (mul_le_one₀ hx (apply_nonneg v _) hy)
  add_mem' hx hy := (v.add_le _ _).trans (max_le hx hy)
  neg_mem' hx := (map_neg_eq_map v _).trans_le hx
  mem_or_inv_mem' x := by
    rcases le_total (v x) 1 with h | h
    · exact .inl h
    exact .inr ((map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h))

theorem finitePlace_le_of_scaling {a b : K}
    (h : ∀ (S : Subring ℂ) [IsIntegrallyClosedIn S ℂ] (m : ℂ),
      m ∈ S → m * (a:ℂ) ∈ S → m * (b:ℂ) ∈ S) (v : FinitePlace K) :
    v b ≤ max (v a) 1 := by
  let T := placeRing v
  letI : Algebra T ℂ := ((algebraMap K ℂ).comp (algebraMap T K)).toAlgebra
  letI : IsScalarTower T K ℂ := .of_algebraMap_eq fun _ => rfl
  let S := (integralClosure T ℂ).toSubring
  have hi (x : K) : (x:ℂ) ∈ S ↔ v x ≤ 1 := by
    change IsIntegral T (algebraMap K ℂ x) ↔ x ∈ T
    rw [isIntegral_algebraMap_iff (algebraMap K ℂ).injective]
    exact ⟨fun hx => Subring.isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T K) hx,
      fun hx => isIntegral_algebraMap (x:= (⟨x,hx⟩ : T))⟩
  have hm (m : K) (h₁ : v m ≤ 1) (h₂ : v (m*a) ≤ 1) : v (m*b) ≤ 1 :=
    (hi _).mp (h S (m:ℂ) ((hi m).mpr h₁) ((hi _).mpr h₂))
  rcases le_total (v a) 1 with ha | ha
  · rw [max_eq_right ha]
    simpa only [one_mul] using hm 1 (map_one v).le (by rwa [one_mul])
  rw [max_eq_left ha]
  have hp : 0 < v a := zero_lt_one.trans_le ha
  have hh := hm a⁻¹ ((map_inv₀ v a).trans_le (inv_le_one_of_one_le₀ ha))
    (by rw [inv_mul_cancel₀ (FinitePlace.pos_iff.mp hp),map_one])
  rw [map_mul,map_inv₀,inv_mul_le_iff₀ hp,mul_one] at hh
  exact hh

end
end ZilberPink.Legendre.CM.Node

/-!
## Bounds for all conjugates of a modular discriminant ratio
-/

namespace ZilberPink.Legendre.CM.Node

open Delta
noncomputable section

/-- The adjugate reverses the multiplier after a determinant correction. -/
theorem inv_slash {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) :
    (slash A z)⁻¹ = (A.det:ℂ)^12 * slash A.adjugate (frac A z) := by
  have hd : (A.det:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have he : frac A.adjugate (frac A z) = z := by
    rw [←frac_mul _ hA hz,Matrix.adjugate_mul]
    simp [frac,row,hd,mul_comm]
  have hr : row A.adjugate (frac A z) 1 * row A z 1 = (A.det:ℂ) := by
    rw [←row_mul _ hA hz,Matrix.adjugate_mul]
    simp [row]
  have hn := left_ne_zero_of_mul (hr.trans_ne hd)
  rw [slash,slash,he,inv_div,←hr,mul_pow]
  field_simp

/-- The constant is independent of the number field, determinant and embedding.
No nonquadraticity assumption is needed once both values lie in the field. -/
theorem slash_conjugate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (x y : K) (A : MatZ) (z : ℂ), 0 < A.det → 0 < z.im →
      (x:ℂ) = J z → (y:ℂ) = slash A z → ∀ σ : K →+* ℂ,
        (A.det:ℝ)^6 * ‖σ y‖ ≤ C * (1 + ‖σ x‖) := by
  obtain ⟨C,hC,h⟩ := slash_bounds
  refine ⟨C,hC,?_⟩
  intro K _ x y A z hA hz hx hy σ
  obtain ⟨τ,hτ⟩ := FrameConjugate.exists_extension K σ
  obtain ⟨u,h₀,h₁,hu⟩ := exists_jInvariant (σ x + 768)
  let w := (Patch.pick u).value u
  have hw : 0 < w.im := (Patch.pick u).positive_value (Patch.covers h₀ h₁)
  have he : σ x = J w := add_right_cancel (hu.symm.trans (J_patch _ (Patch.covers h₀ h₁)).symm)
  obtain ⟨B,hB,_,hs⟩ := exists_map_slash (σ:=τ) hA hz hw (by rw [←hx,hτ,he])
  rw [←hτ y,hy,hs,he,←hB]
  exact (h B w (hB.symm ▸ hA) hw).1

end
end ZilberPink.Legendre.CM.Node

/-!
## Absolute logarithmic height of a modular discriminant ratio

Write `s = Δ(Az) / ((cz+d)^12 Δ(z))` with positive determinant `N`.
The scaled ratio `N^12 s` costs at most the height of `J(z)` plus
`6 log N + O(1)`. Applying this to the adjugate bounds the height
of `s` in terms of `J(Az)` instead.
-/

namespace ZilberPink.Legendre.CM.Node

open NumberField Precision.LineApprox
noncomputable section

private theorem height_of_local_bounds {K : Type} [Field K] [NumberField K]
    (x s : K) (G : ℝ) (hG : 1 ≤ G)
    (hi : ∀ σ : K →+* ℂ, ‖σ s‖ ≤ G * max ‖σ x‖ 1)
    (hf : ∀ v : FinitePlace K, v s ≤ max (v x) 1) :
    absoluteHeight s ≤ absoluteHeight x + Real.log G := by
  have hi' (w : InfinitePlace K) : max (w s) 1 ≤ G * max (w x) 1 := by
    rw [← w.norm_embedding_eq, ← w.norm_embedding_eq]
    exact max_le (hi _) (one_le_mul_of_one_le_of_one_le hG (le_max_right _ _))
  have hm : Height.mulHeight₁ s ≤ G ^ Module.finrank ℚ K * Height.mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, ← mul_assoc,
      ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro w _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hi' w) _
    exact finprod_le_finprod (by fun_prop) (fun _ => by positivity) (by fun_prop)
      (fun w => max_le (hf w) (le_max_right _ _))
  have d : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h := Real.log_le_log (Height.mulHeight₁_pos s) hm
  rw [Real.log_mul (by positivity) (Height.mulHeight₁_pos x).ne', Real.log_pow,
    ← Height.logHeight₁_eq_log_mulHeight₁, ← Height.logHeight₁_eq_log_mulHeight₁] at h
  unfold absoluteHeight
  rw [div_le_iff₀ d, add_mul, div_mul_cancel₀ _ d.ne']
  linarith only [h]

/-- The same absolute constant works for every determinant and every number field. -/
theorem scaled_slash_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x s : K)
      (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
      (x:ℂ) = Delta.J z → (s:ℂ) = slash A z →
      absoluteHeight ((N:K)^12 * s) ≤ absoluteHeight x + 6 * Real.log N + C := by
  obtain ⟨C,hC,h⟩ := slash_conjugate_bound
  refine ⟨Real.log (1 + 2*C), Real.log_nonneg (by linarith), ?_⟩
  intro K _ x s N A z hN hA hz hx hs
  have hA' : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  let G := (N:ℝ)^6 * (1 + 2*C)
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN') (by linarith)
  have hi (σ : K →+* ℂ) : ‖σ ((N:K)^12 * s)‖ ≤ G * max ‖σ x‖ 1 := by
    have hb := h K x s A z hA' hz hx hs σ
    rw [hA, Int.cast_natCast] at hb
    have hu : 1 + ‖σ x‖ ≤ 2 * max ‖σ x‖ 1 :=
      by linarith [le_max_left ‖σ x‖ 1, le_max_right ‖σ x‖ 1]
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ = (N:ℝ)^6 * ((N:ℝ)^6 * ‖σ s‖) := by ring
      _ ≤ (N:ℝ)^6 * (C * (2 * max ‖σ x‖ 1)) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hu hC.le)) (by positivity)
      _ ≤ G * max ‖σ x‖ 1 := by
        rw [← mul_assoc C, ← mul_assoc]
        unfold G
        gcongr
        linarith
  have hf (v : FinitePlace K) : v ((N:K)^12 * s) ≤ max (v x) 1 := by
    apply finitePlace_le_of_scaling _ v
    intro S _ m hm hmx
    change m * ((N:ℂ)^12 * (s:ℂ)) ∈ S
    rw [hs]
    rw [hx] at hmx
    exact scaled_slash_mem hN S hz hm hmx A hA
  have ht := height_of_local_bounds x ((N:K)^12 * s) G hG hi hf
  unfold G at ht
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at ht
  simpa [add_assoc] using ht

/-- Rationality and absolute height bounds in both directions of a
non-CM isogeny. No primitivity or minimality of the matrix is used. -/
theorem slash_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
      ¬ Coordinates.UpperCharts.QuadraticSlope z →
      (x:ℂ) = Delta.J z → (y:ℂ) = Delta.J (frac A z) →
      ∃ s : K, (s:ℂ) = slash A z ∧
        absoluteHeight ((N:K)^12 * s) ≤ absoluteHeight x + 6 * Real.log N + C ∧
        absoluteHeight s ≤ absoluteHeight y + 6 * Real.log N + C := by
  obtain ⟨C,hC,h⟩ := scaled_slash_height
  refine ⟨C,hC,?_⟩
  intro K _ x y N A z hN hA hz hn hx hy
  have hp : 0 < A.det := by rw [hA]; exact_mod_cast hN
  let s : K := ⟨slash A z, slash_mem_field K hp hz hn (hx ▸ x.prop) (hy ▸ y.prop)⟩
  refine ⟨s, rfl, h K x s N A z hN hA hz hx rfl, ?_⟩
  have hd : A.adjugate.det = N := by rw [Matrix.det_adjugate, hA]; simp
  let t : K := s⁻¹ / (N:K)^12
  have ht : (t:ℂ) = slash A.adjugate (frac A z) := by
    change (slash A z)⁻¹ / (N:ℂ)^12 = _
    rw [inv_slash hp hz, hA, Int.cast_natCast,
      mul_div_cancel_left₀ _ (pow_ne_zero 12 (Nat.cast_ne_zero.mpr hN.ne'))]
  have hr := h K y t N A.adjugate (frac A z) hN hd (frac_pos hp hz) hy ht
  have hNZ : (N:K)^12 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  rw [show (N:K)^12 * t = s⁻¹ from mul_div_cancel₀ _ hNZ] at hr
  simpa only [absoluteHeight, Height.logHeight₁_inv] using hr

end
end ZilberPink.Legendre.CM.Node
