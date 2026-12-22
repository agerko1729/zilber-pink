import ZilberPink.EllipticPeriods.VectorDisk

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve CauchyJet Filter Metric
open scoped Topology
noncomputable section

variable (D : Curve) (u : D.Center)

theorem table_quotient (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : ℕ} {α β s : ℂ} {K : ℝ} (c : Table L),
      0 ≤ K → (∀ i j k, ‖(c i j k:ℂ)‖ ≤ Real.exp K) → ‖s‖ ≤ B → ‖α+β*s‖ ≤ B →
      let T := Real.exp (K+3*L*(1+(n:ℝ)^9))
      ∃ g f : ℂ → ℂ, g 0 = 1 ∧ DiskBound g (radius n) T ∧ DiskBound f (radius n) T ∧
        ∀ t, regularRay D u s t → f t = g t * ray D c u.z α β s t := by
  filter_upwards [fixed_clearance D u B] with n hn L α β s K c hK hc hs hv T
  let S := (n:ℝ)^9
  obtain ⟨_,g₁,f₁,a,h₁,k₁,e₁⟩ := hn 1 (by simpa)
  obtain ⟨_,g₂,f₂,b,h₂,k₂,e₂⟩ := hn s hs
  have k₃ := (hn _ hv).1
  have h₃ : DiskBound (fun _ : ℂ => (1:ℂ)) (radius n) (Real.exp S) :=
    ⟨h₁.pos,fun _ _ => analyticAt_const,fun _ _ => by rw [norm_one];apply Real.one_le_exp_iff.mpr; positivity⟩
  obtain ⟨f,hf,he⟩ := homogenize c hc h₁ h₂ h₃ k₁ k₂ k₃
  let g := fun t => (g₁ t*g₂ t*1)^L
  refine ⟨g,f,by simp [g,a,b],⟨hf.pos,?_,?_⟩,hf,?_⟩
  · intro t h
    exact (((h₁.analytic t h).mul (h₂.analytic t h)).mul (h₃.analytic t h)).pow _
  · intro t h
    rw [show g t = (g₁ t*g₂ t*1)^L from rfl,norm_pow,norm_mul,norm_mul]
    calc
      _ ≤ (Real.exp S * Real.exp S * Real.exp S)^L := by
        gcongr
        exacts [h₁.bound t h,h₂.bound t h,h₃.bound t h]
      _ ≤ Real.exp (K+3*(L:ℝ)*(1+S)) := by
        rw [←Real.exp_add,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
        linarith only [hK,Nat.cast_nonneg (α:=ℝ) L]
  intro t hr
  simp only [one_mul] at e₁
  exact he _ _ _ _ (e₁ t hr.1) (e₂ t hr.2) (one_mul _).symm

private theorem coefficient_unit {f g p : ℂ → ℂ} {H k : ℕ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 1) (he : f =ᶠ[𝓝 0] fun z => g z * p z)
    (hz : ∀ j < H, coefficient p j = 0) (hk : k ≤ H) : coefficient f k = coefficient p k := by
  have hne : g 0 ≠ 0 := hg₀.trans_ne one_ne_zero
  have hp : AnalyticAt ℂ p 0 := by
    refine (hf.div hg hne).congr ?_
    filter_upwards [he,hg.continuousAt.eventually_ne hne] with z he hn
    change f z / g z = p z
    rw [he,mul_div_cancel_left₀ _ hn]
  have h (j : ℕ) (hj : j < H) : iteratedDeriv j p 0 = 0 := by
    have ht := hz j hj
    rw [coefficient,smul_eq_mul,mul_eq_zero] at ht
    exact ht.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
  rw [coefficient,coefficient,he.iteratedDeriv_eq,iteratedDeriv_fun_mul hg.contDiffAt hp.contDiffAt,
    Finset.sum_eq_single 0]
  · simp [hg₀]
  · intro j hj hne
    have hl := Finset.mem_range.mp hj
    rw [h (k-j) (by omega),mul_zero]
  simp

theorem interpolate (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {L H : ℕ} {α β s : ℂ} {K : ℝ} (c : Table L),
      0 ≤ K → (∀ i j k, ‖(c i j k:ℂ)‖ ≤ Real.exp K) → ‖s‖ ≤ B → ‖α+β*s‖ ≤ B →
      let M := 4*n
      let m := (M:ℝ)
      let r := (m^(4*M))⁻¹
      let p := ray D c u.z α β s
      let a := ((H*n:ℕ):ℝ)/2
      K+3*L*(1+(n:ℝ)^9) ≤ a → (∀ j < H, coefficient p j = 0) →
      (∀ i : ℕ, 1 ≤ i → i ≤ M → ∀ z, ‖z-(i:ℂ)‖ = r →
        regularRay D u s z ∧ ‖p z‖ ≤ Real.exp a * r^H) →
      ‖coefficient p H‖ ≤ (m^(H*n))⁻¹ := by
  filter_upwards [eventually_ge_atTop 1,table_quotient D u B hB] with n hn h L H α β s K c hK hc hs hv M m r p a hcost hzero hin
  let R := 2*m^2
  have hm : 4 ≤ m := by
    change (4:ℝ) ≤ (M:ℝ)
    exact_mod_cast (show 4 ≤ M by unfold M;omega)
  have hR : 1 ≤ R := by unfold R;nlinarith
  have hpos : 0 < r := by unfold r;positivity
  have hr : r ≤ 1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by linarith : 1 ≤ m))
  have hT := Real.exp_le_exp.mpr hcost
  have ha : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by unfold a;positivity)
  have hpow : Real.exp a * Real.exp a ≤ m^(H*n) := by
    rw [←Real.exp_add,show a+a = ((H*n:ℕ):ℝ)*1 by unfold a;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _
  obtain ⟨g,f,hg₀,hg,hf,he⟩ := h c hK hc hs hv
  have hz₀ : ‖(0:ℂ)‖ ≤ R := by rw [norm_zero];linarith
  have he₀ : f =ᶠ[𝓝 0] fun t => g t * p t := by
    have hu (b : ℂ) : ∀ᶠ t : ℂ in 𝓝 0, u.z+b*t ∉ D.L.lattice := by
      have ht : Tendsto (fun t : ℂ => u.z+b*t) (𝓝 0) (𝓝 u.z) := by
        simpa using (show Continuous (fun t : ℂ => u.z+b*t) by fun_prop).tendsto 0
      exact ht.eventually (D.L.isClosed_lattice.isOpen_compl.eventually_mem u.regular)
    filter_upwards [hu 1,hu s] with t ht ht'
    exact he t ⟨by simpa using ht,ht'⟩
  have hj (k : ℕ) (hk : k ≤ H) : coefficient f k = coefficient p k :=
    coefficient_unit (hf.analytic 0 hz₀) (hg.analytic 0 hz₀) hg₀ he₀ hzero hk
  rw [←hj H le_rfl]
  apply uniform_interpolation hn hf.analytic (fun j hh => (hj j hh.le).trans (hzero j hh))
  · exact fun z hz => ((hf.bound z hz.le).trans hT).trans
      ((le_mul_of_one_le_right (Real.exp_pos a).le ha).trans hpow)
  intro i hi hi' z hz
  have hnorm : ‖z‖ ≤ R := by
    have hl := norm_sub_norm_le z (i:ℂ)
    rw [Complex.norm_natCast,hz] at hl
    have hk : (i:ℝ) ≤ m := Nat.cast_le.mpr hi'
    unfold R
    nlinarith
  obtain ⟨hr,hb⟩ := hin i hi hi' z hz
  rw [he z hr,norm_mul]
  refine (mul_le_mul ((hg.bound z hnorm).trans hT) hb (norm_nonneg _) (Real.exp_pos a).le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hpos.le _)

end
end ZilberPink.Schneider.ExpPeriod.Vector

/-!
# A slope disk around the elliptic period

Each integer translate returns both elliptic coordinates exactly
after a change of slope. The exponential incurs a small error,
uniformly controlled on a disk in the exponent.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve CauchyJet Filter Real
open scoped Topology
noncomputable section

theorem slope_disk (D : Curve) (u : D.Center) (K : ℝ) :
  ∀ᶠ b : ℕ in atTop, ∀ {α β:ℂ} {n L H:ℕ} (c : Curve.Table L),
    ‖α‖ ≤ K → ‖β‖ ≤ K → b^8 ≤ n → (L+1)*n^9 ≤ H →
    (∀ i j k, ‖(c i j k:ℂ)‖ ≤ exp ((H:ℝ)*(b:ℝ)^2)) →
    ‖α+β*D.tau-RatioLog.turn‖ ≤ exp (-((n:ℝ)^4 * (H:ℝ)^2)) →
    (∀ s j, j < H → CauchyJet.coefficient (ray D c u.z α β s) j = 0) →
    ∀ s : ℂ, ‖s-D.tau‖ ≤ exp (-(32*Curve.gain n)) →

      ‖coefficient (ray D c u.z α β s) H‖ ≤ exp (-((H:ℝ)*gain n)) := by
  let U := 2+‖D.tau‖
  let B := max U (K+K*U)
  have hB : 1 ≤ B := (show 1 ≤ U by unfold U;linarith [norm_nonneg D.tau]).trans (le_max_left ..)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (interpolate D u B hB)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 16,fixed_disk D u B hB]
    with b hb hb' hd α β n L H c hα hβ hn hL hc he hz s hs
  obtain ⟨hbn,hH,hout,hin⟩ := margins hb' hn hL
  have hn' : 1 ≤ n := by omega
  obtain ⟨hj,hr⟩ := slope_radius hn' hs
  have ht (q : ℂ) (hq : ‖q-s‖ ≤ 1) : ‖q‖ ≤ B ∧ ‖α+β*q‖ ≤ B := by
    have hv : ‖q‖ ≤ U := by
      unfold U
      linarith only [norm_sub_norm_le q s,norm_sub_norm_le s D.tau,hj,hq]
    refine ⟨hv.trans (le_max_left ..),(norm_add_le _ _).trans ?_⟩
    rw [norm_mul]
    exact (add_le_add hα (mul_le_mul hβ hv (norm_nonneg _) ((norm_nonneg _).trans hβ))).trans (le_max_right ..)
  let r := exp (-(16*gain n))
  let δ := exp (-(b:ℝ))
  let X := exp ((H:ℝ)*(b:ℝ)^2+3*L*(1+b))
  have hr' : ((((4*n:ℕ):ℝ)^(4*(4*n))))⁻¹ = r := by
    rw [show 4*(4*n) = 16*n by omega, gain_power hn']
    rfl
  have hδ : r ≤ δ := exp_le_exp.mpr (by
    linarith only [le_gain hn',Nat.cast_nonneg (α:=ℝ) n,show (b:ℝ) ≤ n by exact_mod_cast hbn])
  have hx : 3*(X/δ^H) ≤ exp ((H:ℝ)*n/2) := by
    unfold X δ
    calc
      _ ≤ exp 2 * (exp ((H:ℝ)*(b:ℝ)^2+3*L*(1+b)) / exp (-(b:ℝ))^H) := by
        gcongr
        linarith only [add_one_le_exp 2]
      _ = exp ((H:ℝ)*(b:ℝ)^2 + 3*L*(1+b) + H*b + 2) := by
        rw [← exp_nat_mul, ← exp_sub, ← exp_add]
        congr 1
        ring
      _ ≤ _ := exp_le_exp.mpr hin
  have hy := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (4*n))).trans
    (error_radius (hb'.trans hbn) hH)
  have hq := ht s (by simp)
  rw [←gain_power hn']
  refine ha n (hb.trans hbn) c (by positivity) hc hq.1 hq.2 (by simpa only [Nat.cast_mul] using hout) (hz s) ?_
  intro i _ hi t he'
  rw [hr'] at he'
  obtain ⟨hu,hv⟩ := inner_circle (show 0 < r from exp_pos _) hδ
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (show 0 ≤ X from (exp_pos _).le) hi he'
    (fun q hq' => hd c hc (ht q hq').1 (ht q hq').2) hz hr hy
  refine ⟨hu,?_⟩
  rw [hr',Nat.cast_mul]
  exact hv.trans (mul_le_mul_of_nonneg_right hx (by positivity))

end
end ZilberPink.Schneider.ExpPeriod.Vector
