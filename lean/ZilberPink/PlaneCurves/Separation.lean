import ZilberPink.HeckeRatio.Bounds

/-!
# Separation near CM targets in distinct Hecke classes

The determinant bounds the two entries in the first column and
the automorphy factor at nearby periods. At the CM targets the
cleared product of the displacement and its conjugate in the
second period belongs to a fixed lattice. This gives a polynomial
lower bound on the distance, including at ramification points of j.
-/

namespace ZilberPink.Legendre.CM

open Filter Set Coordinates.UpperCharts
open scoped Topology
noncomputable section

theorem j_lift {z : ℂ} (hz : 0 < z.im) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ U ∈ 𝓝 z, ∀ᶠ x in 𝓝 (Andre.j z),
      ∃ p ∈ U, 0 < p.im ∧ Andre.j p = x ∧ ‖p-z‖ ≤ 1 ∧ ‖p-z‖^n ≤ C*‖x-Andre.j z‖ := by
  have hf : AnalyticAt ℂ Andre.j z := (Delta.modular_J.analytic z hz).add analyticAt_const
  have hpos := Complex.continuous_im.continuousAt.tendsto.eventually (eventually_gt_nhds hz)
  have hn : ¬ ∀ᶠ p in 𝓝 z, Andre.j p = Andre.j z := by
    intro h
    haveI : Countable MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    let S := range (fun A : MatZ => frac A z)
    have hS : S.Countable := countable_range _
    have hm : S ∈ 𝓝 z := by
      filter_upwards [h,hpos] with p hp hg
      obtain ⟨A,hA⟩ := (Delta.J_eq_iff hg hz).mp (add_right_cancel hp)
      exact ⟨A,hA⟩
    obtain ⟨_,hh,h'⟩ := mem_closure_iff_nhds.mp (hS.dense_compl ℂ z) S hm
    exact h' hh
  have ho := hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have ha : AnalyticAt ℂ (fun p => Andre.j p-Andre.j z) z := hf.sub analyticAt_const
  obtain ⟨n,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using hn)
  let r := ‖g z‖/2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hg₀)
  have hl := hg.continuousAt.norm.tendsto.eventually (eventually_gt_nhds (half_lt_self (norm_pos_iff.mpr hg₀)))
  refine ⟨n,r⁻¹,inv_pos.mpr hr,fun U hU => ho ?_⟩
  rw [mem_map]
  filter_upwards [hU,hpos,he,hl,Metric.ball_mem_nhds z zero_lt_one] with p hp hp' he hg' hd
  refine ⟨p,hp,hp',rfl,(by rw [Metric.mem_ball,dist_eq_norm] at hd; exact hd.le),?_⟩
  rw [he,norm_smul,norm_pow,inv_mul_eq_div,le_div_iff₀ hr]
  exact mul_le_mul_of_nonneg_left hg'.le (by positivity)

private theorem lattice_gap {z : ℂ} (hz : 0 < z.im) (a b : ℤ) (h : (a:ℂ)*z+b ≠ 0) :
    min 1 z.im ≤ ‖(a:ℂ)*z+b‖ := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hh;exact h (by simp [ha,hh])
    rw [ha,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast]
    exact (min_le_left ..).trans (by exact_mod_cast Int.one_le_abs hb)
  have hi := Complex.abs_im_le_norm ((a:ℂ)*z+b)
  simp only [Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    zero_mul,add_zero,abs_mul,abs_of_pos hz] at hi
  have ha' : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  exact (min_le_right ..).trans ((le_mul_of_one_le_left hz.le ha').trans hi)

private def gap (A : MatZ) (z w : ℂ) := row A z 0 - w*row A z 1

private theorem gap_ne {z w : ℂ} (hz : 0 < z.im) {A : MatZ} (hA : 0 < A.det)
    (h : frac A z ≠ w) : gap A z w ≠ 0 := by
  intro hh
  exact h ((div_eq_iff (row_ne hA hz)).mpr (sub_eq_zero.mp hh))

private theorem cm_gap {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h₁ : QuadraticSlope z) (h₂ : QuadraticSlope w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : MatZ), 0 < A.det → frac A z ≠ w →
      1 ≤ C*‖gap A z w‖*‖gap A z (star w)‖ := by
  obtain ⟨D,i,j,hD,hz',_⟩ := integral_quadratic hz h₁
  obtain ⟨E,k,l,hE,hw',_⟩ := integral_quadratic hw h₂
  have hs : (E:ℂ)*(w+star w) = k := by
    have hh := congrArg Complex.im hw'
    simp only [pow_two,Complex.mul_im,Complex.add_im,Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero] at hh
    have hr : (E:ℝ)*(w.re+w.re) = k := by
      apply mul_right_cancel₀ hw.ne'
      linear_combination hh
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
  have hp : (E:ℂ)*w*star w = -l := by linear_combination w*hs - hw'
  let r := min 1 z.im
  have hr : 0 < r := lt_min zero_lt_one hz
  refine ⟨‖(D:ℂ)*(E:ℂ)‖/r,div_pos (norm_pos_iff.mpr (mul_ne_zero
    (Int.cast_ne_zero.mpr hD.ne') (Int.cast_ne_zero.mpr hE.ne'))) hr,?_⟩
  intro A hA hne
  have hn : frac A z ≠ star w := by
    intro hh
    have hv := frac_pos hA hz
    rw [hh] at hv
    change 0 < -w.im at hv
    linarith
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let u := E*a^2-k*a*c-l*c^2
  let v := 2*E*a*b-k*(a*d+b*c)-2*l*c*d
  let t := E*b^2-k*b*d-l*d^2
  have he : (D:ℂ)*E*gap A z w*gap A z (star w) = (↑(u*i+D*v):ℂ)*z+↑(u*j+D*t) := by
    have h : (E:ℂ)*gap A z w*gap A z (star w) = (u:ℂ)*z^2+v*z+t := by
      unfold gap row u v t a b c d
      push_cast
      linear_combination -((A 0 0:ℂ)*z+A 0 1)*((A 1 0:ℂ)*z+A 1 1)*hs + ((A 1 0:ℂ)*z+A 1 1)^2*hp
    push_cast
    linear_combination (D:ℂ)*h + (u:ℂ)*hz'
  have hh := lattice_gap hz _ _ (he.symm.trans_ne (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hD.ne') (Int.cast_ne_zero.mpr hE.ne'))
      (gap_ne hz hA hne)) (gap_ne hz hA hn)))
  rw [←he,norm_mul,norm_mul] at hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div₀ hr]
  exact hh

private def region (T : ℝ) : Set ℂ := {z | ‖z‖ < T ∧ 1 < z.im*T}

private theorem region_open (T : ℝ) : IsOpen (region T) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const))

private theorem region_large {z : ℂ} (hz : 0 < z.im) : ∀ᶠ T : ℝ in atTop, z ∈ region T := by
  filter_upwards [eventually_gt_atTop ‖z‖,eventually_gt_atTop (1/z.im)] with T hT hh
  exact ⟨hT,by rw [mul_comm];exact (div_lt_iff₀ hz).mp hh⟩

private theorem row_bound {T : ℝ} (hT : 1 ≤ T) {p q : ℂ}
    (hp : p ∈ region T) (hq : q ∈ region T) {N : ℕ} (hN : 0 < N)
    {A : MatZ} (hA : A.det = N) (he : frac A p = q) :
    ‖row A p 1‖ ≤ T*N ∧ ∀ i, ‖(A i 0:ℂ)‖ ≤ T^3*N := by
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  have hdet : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have hrow := row_ne hdet hp'
  have hv := frac_im A p
  rw [he,hA,Int.cast_natCast,←Complex.sq_norm,eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hrow))] at hv
  have hN' : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hr : ‖row A p 1‖ ≤ T*N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ ≤ q.im*T*‖row A p 1‖^2 := le_mul_of_one_le_left (by positivity) hq.2.le
      _ = (N:ℝ)*p.im*T := by rw [mul_right_comm,hv]
      _ ≤ (N:ℝ)*T*T := by gcongr;exact (Complex.im_le_norm _).trans hp.1.le
      _ ≤ (T*(N:ℝ))^2 := by nlinarith only [mul_le_mul_of_nonneg_left hN' (show 0 ≤ (N:ℝ)*T*T by positivity)]
  refine ⟨hr,fun i => ?_⟩
  have hl : ‖row A p i‖ ≤ T*(T*N) := by
    fin_cases i
    · have he' : row A p 0 = q*row A p 1 := (div_eq_iff hrow).mp he
      change ‖row A p 0‖ ≤ _
      rw [he',norm_mul]
      exact mul_le_mul hq.1.le hr (by positivity) (by positivity)
    exact hr.trans (le_mul_of_one_le_left (by positivity) hT)
  have hm : ‖(A i 0:ℂ)‖*p.im ≤ ‖row A p i‖ := by
    have h := Complex.abs_im_le_norm (row A p i)
    simpa [row,Complex.mul_im,abs_mul,abs_of_pos hp'] using h
  calc
    _ ≤ ‖(A i 0:ℂ)‖*(p.im*T) := le_mul_of_one_le_right (by positivity) hp.2.le
    _ ≤ (T*(T*N))*T := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (hm.trans hl) (by positivity)
    _ = _ := by ring

private theorem near_bound {T : ℝ} (hT : 1 ≤ T) {p q : ℂ}
    (hp : p ∈ region T) (hq : q ∈ region T) {N : ℕ} (hN : 0 < N)
    {A : MatZ} (hA : A.det = N) (he : frac A p = q) (z w : ℂ) (hw : ‖w‖ ≤ T) :
    ‖gap A z w‖ ≤ (T^3+T*T^3+T)*N*max ‖p-z‖ ‖q-w‖ := by
  obtain ⟨hr,hc⟩ := row_bound hT hp hq hN hA he
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  have hdet : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have he' : row A p 0 = q*row A p 1 := (div_eq_iff (row_ne hdet hp')).mp he
  have hid : gap A z w = ((A 0 0:ℂ)-w*A 1 0)*(z-p)+row A p 1*(q-w) := by
    unfold gap row at *
    linear_combination he'
  have hb : ‖(A 0 0:ℂ)-w*A 1 0‖ ≤ T^3*N+T*(T^3*N) := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact add_le_add (hc 0) (mul_le_mul hw (hc 1) (by positivity) (by positivity))
  rw [hid]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_sub_rev z p]
  let m := max ‖p-z‖ ‖q-w‖
  calc
    _ ≤ (T^3*N+T*(T^3*N))*m+(T*N)*m := add_le_add
      (mul_le_mul hb (le_max_left ..) (by positivity) (by positivity))
      (mul_le_mul hr (le_max_right ..) (by positivity) (by positivity))
    _ = _ := by unfold m;ring

/-- Near two CM targets the determinant controls the distance to
the two target periods unless the correspondence contains the targets. -/
private theorem period_bound {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h₁ : QuadraticSlope z) (h₂ : QuadraticSlope w) :
    ∃ (T C : ℝ), z ∈ region T ∧ w ∈ region T ∧ 0 < C ∧ ∀ {p q : ℂ},
      p ∈ region T → q ∈ region T → ∀ {N : ℕ} {A : MatZ}, 0 < N → A.det = N →
      frac A p = q → frac A z ≠ w → 1 ≤ C*(N:ℝ)^2*max ‖p-z‖ ‖q-w‖ := by
  obtain ⟨T,hT,hz',hw'⟩ := ((eventually_ge_atTop (1:ℝ)).and ((region_large hz).and (region_large hw))).exists
  obtain ⟨C,hC,h⟩ := cm_gap hz hw h₁ h₂
  let L := T^3+T*T^3+T
  have hL : 0 < L := by unfold L;positivity
  refine ⟨T,2*T*C*L^2,hz',hw',by positivity,fun {p q} hp hq {N A} hN hA he hn => ?_⟩
  have ha := near_bound hT hp hq hN hA he z w hw'.1.le
  have hb := near_bound hT hp hq hN hA he z (star w) (by rw [norm_star];exact hw'.1.le)
  have hv : max ‖p-z‖ ‖q-star w‖ ≤ 2*T := by
    rw [two_mul]
    exact max_le ((norm_sub_le _ _).trans (add_le_add hp.1.le hz'.1.le))
      ((norm_sub_le _ _).trans (add_le_add hq.1.le (by rw [norm_star];exact hw'.1.le)))
  have hc : ‖gap A z (star w)‖ ≤ L*N*(2*T) :=
    hb.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  calc
    _ ≤ C*‖gap A z w‖*‖gap A z (star w)‖ := h A (hA.symm ▸ Int.natCast_pos.mpr hN) hn
    _ ≤ C*(L*N*max ‖p-z‖ ‖q-w‖)*(L*N*(2*T)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hC.le) hc (by positivity) (by positivity)
    _ = _ := by ring

private theorem power_bound {s t a b U V Q : ℝ} {n m : ℕ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ U) (hq : 0 ≤ Q)
    (hs' : s ≤ 1) (ht' : t ≤ 1) (h₁ : s^n ≤ U*a) (h₂ : t^m ≤ V*b) (h : 1 ≤ Q*max s t) :
    1 ≤ Q^(n+m)*max U V*max a b := by
  have hl : (max s t)^(n+m) ≤ max U V*max a b := by
    rcases le_total t s with h|h
    · rw [max_eq_left h,pow_add]
      exact ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs hs')).trans h₁).trans
        (mul_le_mul (le_max_left ..) (le_max_left ..) ha (hu.trans (le_max_left ..)))
    rw [max_eq_right h,pow_add]
    exact ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht ht')).trans h₂).trans
      (mul_le_mul (le_max_right ..) (le_max_right ..) hb (hu.trans (le_max_left ..)))
  refine (one_le_pow₀ (n:=n+m) h).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- A bound for the matrices carrying one CM center to the other
suffices. Matrices missing the centers already have polynomial
separation without any constraint on nearby invariant values. -/
theorem separated_cm_of_center {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hz' : QuadraticSlope z) (hw' : QuadraticSlope w) (P : ℕ → ℂ → ℂ → Prop)
    (hb : ∃ (B : ℝ) (k : ℕ), 0 < B ∧ ∀ᶠ p in 𝓝 z, ∀ (A : MatZ) (N : ℕ),
      0 < N → A.det = N → frac A z = w → P N (Andre.j p) (Andre.j (frac A p)) →
        1 ≤ B * (N:ℝ)^k * ‖p-z‖) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      P N x y → 1 ≤ C * (N:ℝ)^k * max ‖x-Andre.j z‖ ‖y-Andre.j w‖ := by
  obtain ⟨D,d',hD,hb⟩ := hb
  obtain ⟨T,L₀,hzT,hwT,hL₀,h⟩ := period_bound hz hw hz' hw'
  let L := max L₀ D
  let b := max 2 d'
  have hL : 0 < L := hL₀.trans_le (le_max_left ..)
  obtain ⟨n,U,hU,hu⟩ := j_lift hz
  obtain ⟨m,V,hV,hv⟩ := j_lift hw
  obtain ⟨r,hr,hp⟩ := Metric.eventually_nhds_iff.mp (hu _ (inter_mem ((region_open T).mem_nhds hzT) hb))
  obtain ⟨s,hs,hq⟩ := Metric.eventually_nhds_iff.mp (hv _ ((region_open T).mem_nhds hwT))
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  let B := L^(n+m)*max U V
  let C := max B R⁻¹
  have hC : 0 < C := (inv_pos.mpr hR).trans_le (le_max_right ..)
  let k := b*(n+m)
  refine ⟨C,k,hC,fun {x y N} hN he hn => ?_⟩
  let d := max ‖x-Andre.j z‖ ‖y-Andre.j w‖
  have hd : 0 ≤ d := (norm_nonneg _).trans (le_max_left ..)
  change 1 ≤ C*(N:ℝ)^k*d
  by_cases hh : d < R
  swap
  · have hi : R⁻¹ ≤ C*(N:ℝ)^k := (le_max_right ..).trans
      (le_mul_of_one_le_right hC.le (one_le_pow₀ (Nat.one_le_cast.mpr hN)))
    rw [←inv_mul_cancel₀ hR.ne']
    exact mul_le_mul hi (le_of_not_gt hh) hR.le (by positivity)
  have hx : dist x (Andre.j z) < r := by
    rw [dist_eq_norm]
    exact ((le_max_left ..).trans_lt hh).trans_le (min_le_left ..)
  have hy : dist y (Andre.j w) < s := by
    rw [dist_eq_norm]
    exact ((le_max_right ..).trans_lt hh).trans_le (min_le_right ..)
  obtain ⟨p,hp',hp₀,hxp,hp₁,hp₂⟩ := hp hx
  obtain ⟨q,hq',hq₀,hyq,hq₁,hq₂⟩ := hq hy
  rw [←hxp,←hyq] at he
  obtain ⟨A,hA,he⟩ := (correspondence_iff_frac hN hp₀ hq₀).mp he
  have hl : 1 ≤ L * (N:ℝ)^b * max ‖p-z‖ ‖q-w‖ := by
    have hN' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
    by_cases ht : frac A z = w
    · rw [←hxp,←hyq,←he] at hn
      refine (hp'.2 A N hN hA ht hn).trans ?_
      exact mul_le_mul (mul_le_mul (le_max_right ..) (pow_le_pow_right₀ hN' (le_max_right ..))
        (by positivity) hL.le) (le_max_left ..) (norm_nonneg _) (by positivity)
    refine (h hp'.1 hq' hN hA he ht).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
      (pow_le_pow_right₀ hN' (le_max_left ..)) (by positivity) hL.le) (by positivity)
  have hg := power_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hU.le (by positivity) hp₁ hq₁ hp₂ hq₂ hl
  calc
    _ ≤ B*(N:ℝ)^k*d := by
      unfold B k d
      rw [pow_mul,mul_right_comm (L^_),←mul_pow]
      exact hg
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hd

/-- The distance from a Hecke correspondence to a fixed pair of
CM values outside that correspondence is bounded below by an
inverse polynomial in its determinant. -/
theorem separated_cm_index {a b : ℂ} (ha : a ∈ Andre.singular) (hb : b ∈ Andre.singular) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      ¬Correspondence N a b → 1 ≤ C*(N:ℝ)^k*max ‖x-a‖ ‖y-b‖ := by
  obtain ⟨z,⟨hz,hz'⟩,rfl⟩ := ha
  obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hb
  apply separated_cm_of_center hz hw hz' hw' (fun N _ _ => ¬ Correspondence N (Andre.j z) (Andre.j w))
  exact ⟨1, 0, zero_lt_one, Eventually.of_forall fun _ A N hN hA he hn =>
    (hn ((correspondence_iff_frac hN hz hw).mpr ⟨A,hA,he⟩)).elim⟩

/-- Uniform for all determinants if the targets lie in different
Hecke classes. No arithmetic condition is imposed on the pair. -/
theorem separated_cm {a b : ℂ} (ha : a ∈ Andre.singular) (hb : b ∈ Andre.singular)
    (hn : ¬IncidenceCount.relatedJ a b) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      1 ≤ C*(N:ℝ)^k*max ‖x-a‖ ‖y-b‖ := by
  obtain ⟨C,k,hC,h⟩ := separated_cm_index ha hb
  exact ⟨C,k,hC,fun hN he => h hN he (fun ht => hn ⟨_,hN,ht⟩)⟩

end
end ZilberPink.Legendre.CM

/-!
# Incompatible CM limits at all complex places
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open IncidenceCount Node.HeckeTarget Set
noncomputable section

theorem singular_integral {a : ℂ} (ha : a ∈ Andre.singular) : IsIntegral ℤ a := by
  rw [Andre.singular_eq] at ha
  obtain ⟨u,hu,rfl⟩ := ha
  exact exceptional_integral_j hu

theorem singular_alg {a : ℂ} (ha : a ∈ Andre.singular) : IsAlgebraic ℚ a :=
  (show IsIntegral ℚ a from (singular_integral ha).tower_top).isAlgebraic

theorem stable {a : ℂ} (ha : a ∈ Andre.singular) (σ : ℂ ≃+* ℂ) :
    σ a ∈ Andre.singular := by
  rw [Andre.singular_eq] at ha ⊢
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨σ u,exceptional_stable hu σ,(map_jInvariant σ u).symm⟩

private theorem distinct_orbits {a b : ℂ} (h : ¬relatedJ a b) (σ : ℂ ≃+* ℂ) :
    ¬relatedJ (σ a) (σ b) := by
  rintro ⟨n,hn,he⟩
  exact h ⟨n,hn,by simpa using he.map hn σ.symm⟩

theorem separation {m l : ℕ} (a : Fin m → ℂ) (b : Fin l → ℂ)
    (ha : ∀ i, a i ∈ Andre.singular) (hb : ∀ j, b j ∈ Andre.singular)
    (h : ∀ i j, ¬relatedJ (a i) (b j)) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ ∀ {u v : ℂ} {N : ℕ}, 0 < N → Correspondence N u v →
      ∀ σ : ℂ ≃+* ℂ, (∀ i, 1 ≤ C*(N:ℝ)^k*‖σ (u-a i)‖) ∨
        (∀ j, 1 ≤ C*(N:ℝ)^k*‖σ (v-b j)‖) := by
  let S := {p : ℂ × ℂ | ∃ i j, ∃ σ : ℂ ≃+* ℂ, p = (σ (a i),σ (b j))}
  have hf (z : ℂ) (hz : z ∈ Andre.singular) : (range (fun σ : ℂ ≃+* ℂ => σ z)).Finite :=
    finite_conjugates (singular_alg hz)
  have hs : S.Finite := by
    apply ((finite_iUnion fun i => hf _ (ha i)).prod (finite_iUnion fun j => hf _ (hb j))).subset
    rintro p ⟨i,j,σ,rfl⟩
    exact ⟨mem_iUnion_of_mem i (mem_range_self σ),mem_iUnion_of_mem j (mem_range_self σ)⟩
  have : Finite S := hs.to_subtype
  have hp (p : S) : ∃ (T : ℝ) (k : ℕ), 0 < T ∧ ∀ {u v : ℂ} {N : ℕ},
      0 < N → Correspondence N u v → 1 ≤ T*(N:ℝ)^k*max ‖u-p.val.1‖ ‖v-p.val.2‖ := by
    obtain ⟨i,j,σ,he⟩ := p.property
    rw [he]
    exact separated_cm (stable (ha i) σ) (stable (hb j) σ) (distinct_orbits (h i j) σ)
  choose T e hT ht using hp
  obtain ⟨C,hC⟩ := Finite.exists_le T
  obtain ⟨k,hk⟩ := Finite.exists_le e
  refine ⟨max C 1,k,le_max_right ..,fun {u v N} hn he σ => ?_⟩
  by_contra! hz
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hz
  let p : S := ⟨_,i,j,σ,rfl⟩
  have hw := ht p hn (he.map hn σ)
  change 1 ≤ T p*(N:ℝ)^e p*max ‖σ u-σ (a i)‖ ‖σ v-σ (b j)‖ at hw
  rw [←map_sub,←map_sub] at hw
  have hr : T p*(N:ℝ)^e p ≤ max C 1*(N:ℝ)^k :=
    mul_le_mul ((hC p).trans (le_max_left ..)) (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (hk p))
      (by positivity) (by positivity)
  have hl := hw.trans (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [mul_max_of_nonneg _ _ (by positivity)] at hl
  exact (not_le_of_gt (max_lt hi hj)) hl

end
end ZilberPink.Legendre.CM.PoleLimits
