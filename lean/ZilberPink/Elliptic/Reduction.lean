import ZilberPink.Elliptic.Model
import ZilberPink.Elliptic.Relation
import ZilberPink.IsogenyHeightField
import ZilberPink.IsogenyHeightFieldCost

/-!
# Reduced periods for arithmetic Legendre parameters

The minimum determinant is attained even after reducing both
periods. The shifted modular invariants lie in a single number
field with polynomially bounded degree and logarithmic heights.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open CM Coordinates.UpperCharts UpperHalfPlane ModularGroup
noncomputable section

private theorem reduced_period {x : ℂ} (hx : x ∉ twice) :
    ∃ z : ℂ, |z.re| ≤ 1 ∧ 1/2 ≤ z.im ∧ Delta.J z + 768 = jInvariant x := by
  have hp := PlaneGraph.mem_pick hx
  let t : ℍ := ⟨(Patch.pick x).value x,(Patch.pick x).positive_value hp⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd t
  let s := g • t
  have hs : |s.re| ≤ 1/2 := hg.2
  have ht : 1/2 ≤ s.im := by
    have h := three_le_four_mul_im_sq_of_mem_fd hg
    change 3 ≤ 4 * s.im ^ 2 at h
    nlinarith only [h,s.im_pos]
  refine ⟨s,hs.trans (by norm_num),ht,?_⟩
  rw [Delta.modular_J.action g t]
  exact Delta.J_patch _ hp

theorem reduced_match {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice)
    (hn : x ∉ exceptional) (hm : PeriodMatch x y) :
    ∃ (z w : ℂ) (A : MatZ), |z.re| ≤ 1 ∧ 1/2 ≤ z.im ∧ |w.re| ≤ 1 ∧ 1/2 ≤ w.im ∧
      ¬QuadraticSlope z ∧ Delta.J z + 768 = jInvariant x ∧ Delta.J w + 768 = jInvariant y ∧
        0 < A.det ∧ A.det = matchIndex x y ∧ frac A z = w := by
  obtain ⟨z,hz,hz',ez⟩ := reduced_period hx
  obtain ⟨w,hw,hw',ew⟩ := reduced_period hy
  have hp : 0 < z.im := lt_of_lt_of_le (by norm_num) hz'
  have hq : 0 < w.im := lt_of_lt_of_le (by norm_num) hw'
  have h : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  have ha := fun hu => hn ((exceptional_iff_singular_modulus h.1 h.2).mpr ⟨z,hp,hu,ez.symm⟩)
  obtain ⟨hN,hc⟩ := matchIndex_spec hx hy hm
  rw [←ez,←ew,correspondence_iff_frac hN hp hq] at hc
  obtain ⟨A,hA,he⟩ := hc
  exact ⟨z,w,A,hz,hz',hw,hw',ha,ez,ew,hA.symm ▸ Nat.cast_pos.mpr hN,hA,he⟩

open Height
variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem shifted_cost (x : K) :
    ∃ u : K, (u:ℂ) + 768 = jInvariant x ∧ parameterCost u ≤ 32 * parameterCost x := by
  let a := (2:K)^8 * (1-x+x^2)^3
  let b := x^2 * (1-x)^2
  let c := (3:K) * 2^8
  let u := a * b⁻¹ - c
  refine ⟨u,?_,?_⟩
  · change algebraMap K ℂ u + 768 = _
    simp only [u,a,b,c,map_sub,map_add,map_mul,map_inv₀,map_one,map_ofNat,map_pow,
      jInvariant,div_eq_mul_inv]
    change (2:ℂ)^8 * (1-(x:ℂ)+(x:ℂ)^2)^3 * ((x:ℂ)^2 * (1-(x:ℂ))^2)⁻¹ - 3*2^8+768 = _
    rw [show (2:ℂ)^8=256 by norm_num,show (3:ℂ)*256=768 by norm_num,sub_add_cancel]
  have h₂ := logHeight₁_add_le (1:K) 1
  have h₃ := logHeight₁_add_le (1:K) 2
  rw [show (1:K)+2=3 by norm_num] at h₃
  have h₁ := logHeight₁_sub_le (1:K) x
  have h₄ := logHeight₁_add_le (1-x) (x^2)
  have ha := logHeight₁_mul_le ((2:K)^8) ((1-x+x^2)^3)
  have hb := logHeight₁_mul_le (x^2) ((1-x)^2)
  have hc := logHeight₁_mul_le (3:K) ((2:K)^8)
  have hv := logHeight₁_mul_le a b⁻¹
  have hu := logHeight₁_sub_le (a*b⁻¹) c
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd : (0:ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have ht := mul_le_of_le_one_right hd hl
  simp only [NumberField.totalWeight_eq_finrank,logHeight₁_pow,logHeight₁_inv,one_add_one_eq_two,
    logHeight₁_one,Nat.cast_ofNat] at h₂ h₃ h₁ h₄ ha hb hc hv hu
  dsimp only [parameterCost,u,a,b,c] at hu hv ⊢
  linear_combination hu + hv + ha + hb + hc + h₃ + 17*h₂ + 3*h₄ + 5*h₁ + 27*ht +
    4*hd + 19*(zero_le_logHeight₁ x)

theorem period_cost {b : ℕ} (hb : 2 ≤ b) {x y z w : ℂ}
    (hx : Cost x b) (hy : Cost y b)
    (hz : Delta.J z + 768 = jInvariant x) (hw : Delta.J w + 768 = jInvariant y) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (u t : K),
      (u:ℂ) = Delta.J z ∧ (t:ℂ) = Delta.J w ∧ parameterCost u + parameterCost t ≤ (b:ℝ)^11 := by
  obtain ⟨K,hK,a,c,rfl,rfl,h⟩ := Cost.compositum hb hx hy
  obtain ⟨u,hu,he⟩ := shifted_cost a
  obtain ⟨t,ht,hf⟩ := shifted_cost c
  have h₅ : 32 ≤ (b:ℝ)^5 := by exact_mod_cast Nat.pow_le_pow_left hb 5
  refine ⟨K,hK,u,t,add_right_cancel (hu.trans hz.symm),add_right_cancel (ht.trans hw.symm),?_⟩
  rw [show (11:ℕ) = 5+6 by decide,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₅ (by positivity))
  linarith only [h,he,hf]

end
end ZilberPink.Legendre.IsogenyHeight

/-!
## The auxiliary identity implies the elliptic field estimate

A bound by a fixed power of the input cost plus the logarithm of
the unknown match index suffices. The identity is proved
in `ZilberPink.Elliptic.Estimate`.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Filter CM Schneider
noncomputable section

private theorem absorb_log (k p : ℕ) :
    ∃ a : ℕ, ∀ {b n : ℕ}, 2 ≤ b → 0 < n →
      (n:ℝ) ≤ ((b:ℝ)^k + Real.log n)^p → n ≤ b^a := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := p)).bound
    (show 0 < 1/(2:ℝ)^(p+1) by positivity)
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  obtain ⟨a,ha⟩ := absorb_constant X 0
  refine ⟨max a ((k+1)*p),fun {b n} hb hn hg => ?_⟩
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn'
  by_cases hx : (n:ℝ) < X
  · exact (ha hb (by simpa using hx.le)).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have he := hX (n:ℝ) (le_of_not_gt hx)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl p),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at he
  have ht : Real.log (n:ℝ) ≤ (b:ℝ)^k := by
    by_contra! ht
    have hz : (n:ℝ) ≤ (2 * Real.log n)^p := hg.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    rw [mul_pow] at hz
    rw [pow_succ, one_div, le_inv_mul_iff₀ (by positivity)] at he
    linarith only [hz,he,hn']
  have hu : (n:ℝ) ≤ (b:ℝ)^((k+1)*p) := by
    rw [pow_mul, pow_succ]
    refine hg.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith only [ht, mul_le_mul_of_nonneg_left hb' (show 0 ≤ (b:ℝ)^k by positivity)]
  exact (show n ≤ b^((k+1)*p) by exact_mod_cast hu).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))

/-- A uniform estimate for a local trivariate identity.
The degree may grow polynomially in the two relative input costs
and logarithmically (up to a fixed power) in the determinant. -/
def JetEstimate : Prop :=
  ∃ k : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (x y : K) (D E : Curve) (N : ℕ) (A : MatZ),
    (x:ℂ) = Delta.J D.tau → (y:ℂ) = Delta.J E.tau →
    D.Normalized → E.Normalized → |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im →
    |E.tau.re| ≤ 1 → 1/2 ≤ E.tau.im → 0 < N → A.det = N → frac A D.tau = E.tau →
    ∃ (u : D.Center) (v : E.Center) (L : ℕ) (c : Curve.Table L),
      (L:ℝ) ≤ (parameterCost x + parameterCost y + Real.log N)^k ∧ c ≠ 0 ∧
      ∀ s i, iteratedDeriv i (D.ray E c u.z v.z
        ((A 1 1:ℂ) / row A D.tau 1) ((A 1 0:ℂ) / row A D.tau 1) s) 0 = 0

/-- The common translation vector of the plane is `(1,z,1)`. -/
theorem speed_relation {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) :
    (A 1 1:ℂ) / row A z 1 + (A 1 0:ℂ) / row A z 1 * z = 1 := by
  rw [div_mul_eq_mul_div, ← add_div, add_comm]
  exact div_self (row_ne hA hz)

/-- Absorbing the logarithmic term removes the unknown determinant from the bound. -/
theorem fieldEstimate_of_jets (h : JetEstimate) : FieldEstimate := by
  apply determinantBound_iff_fieldEstimate.mp
  rw [determinantBound_iff_matchIndex]
  obtain ⟨k,h⟩ := h
  obtain ⟨p,hp⟩ := absorb_log 11 (k*4)
  refine ⟨p,fun {b} hb {x y} hx hy hX hY hn => ?_⟩
  by_cases hm : PeriodMatch x y
  swap
  · have h₀ := mt (matchIndex_pos_iff hx hy).mp hm
    omega
  let N := matchIndex x y
  have hN : 0 < N := (matchIndex_spec hx hy hm).1
  obtain ⟨z,w,A,hz,hz',hw,hw',hq,ex,ey,hA,hdet,he⟩ := reduced_match hx hy hn hm
  obtain ⟨K,hK,x',y',ex',ey',hb'⟩ := period_cost hb hX hY ex ey
  have hzpos : 0 < z.im := lt_of_lt_of_le (by norm_num) hz'
  obtain ⟨_,_,hs⟩ := Curve.arithmetic_speed
  obtain ⟨D,E,ez,ew,hd,he',_⟩ := hs K x' y' N A z hN hdet hzpos hq ex' (by rwa [he])
  rw [he] at ew
  obtain ⟨u,v,L,c,hL,hc,hj⟩ := h K x' y' D E N A (by rwa [ez]) (by rwa [ew]) hd he'
    (by rwa [ez]) (by rwa [ez]) (by rwa [ew]) (by rwa [ew]) hN hdet (by rwa [ez,ew])
  have hdir : (A 1 1:ℂ) / row A D.tau 1 ≠ 0 ∨ (A 1 0:ℂ) / row A D.tau 1 ≠ 0 := by
    by_contra! hdir
    have h₁ := speed_relation hA (show 0 < D.tau.im from D.positive)
    simp only [hdir.1,hdir.2,zero_mul,zero_add,zero_ne_one] at h₁
  obtain ⟨n,hn',hl,hr⟩ := Curve.correspondence_of_jets D E u.regular v.regular hdir hc hj
  rw [ez,ew,ex,ey] at hr
  have hi : N ≤ L^4 := (show N ≤ n from Nat.sInf_le ⟨hn',hr⟩).trans hl
  have hu : 0 ≤ parameterCost x' + parameterCost y' + Real.log N :=
    by linarith [one_le_parameterCost x',one_le_parameterCost y',Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)]
  apply hp hb hN
  rw [pow_mul]
  exact (show (N:ℝ) ≤ (L:ℝ)^4 by exact_mod_cast hi).trans
    (pow_le_pow_left₀ (by positivity) (hL.trans (pow_le_pow_left₀ hu (add_le_add_left hb' _) k)) 4)

end
end ZilberPink.Legendre.IsogenyHeight
