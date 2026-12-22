import ZilberPink.EllipticPeriods.VectorJets
import ZilberPink.Elliptic.Slopes

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve CauchyJet Real Filter
open scoped Topology
noncomputable section

variable {L H : ℕ} (D : Curve) (u : D.Center) (c : Table L) (α β s : ℂ)

def regularRay (t : ℂ) := u.z+t ∉ D.L.lattice ∧ u.z+s*t ∉ D.L.lattice

def offset (t x : ℂ) :=
  planeValue c (D.xFn (u.z+t)) (D.xFn (u.z+s*t)) (Complex.exp ((α+β*s)*t+x))

theorem offset_zero (t : ℂ) : offset D u c α β s t 0 = ray D c u.z α β s t := by
  rw [offset,ray,add_zero]

theorem ray_analytic {t : ℂ} (h : regularRay D u s t) : AnalyticAt ℂ (ray D c u.z α β s) t := by
  have hx := (D.x_analytic h.1).comp_of_eq (analyticAt_const.fun_add analyticAt_id) rfl
  have hy := (D.x_analytic h.2).comp_of_eq
    (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)) rfl
  have hz : AnalyticAt ℂ (fun z => Complex.exp ((α+β*s)*z)) t :=
    (analyticAt_const.fun_mul analyticAt_id).cexp
  unfold ray planeValue
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => (((analyticAt_const.mul (hx.pow _)).mul (hy.pow _)).mul (hz.pow _))

theorem offset_analytic (t x : ℂ) : AnalyticAt ℂ (offset D u c α β s t) x := by
  unfold offset planeValue
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ((analyticAt_const.fun_add analyticAt_id).cexp.pow _)

theorem fixed_disk (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ b : ℕ in atTop, ∀ {α β s : ℂ} {L : ℕ} {P : ℝ} (c : Table L),
      (∀ i j k, ‖(c i j k:ℂ)‖ ≤ exp P) → ‖s‖ ≤ K → ‖α+β*s‖ ≤ K →
        ∀ t, ‖t‖ ≤ exp (-(b:ℝ)) → regularRay D u s t ∧
          ∀ x : ℂ, ‖x‖ ≤ 1 → ‖offset D u c α β s t x‖ ≤ exp (P+3*L*(1+b)) := by
  let C := ‖D.xFn u.z‖+1
  have h : ∀ᶠ t in 𝓝 u.z, t ∉ D.L.lattice ∧ ‖D.xFn t‖ ≤ C := by
    filter_upwards [D.L.isClosed_lattice.isOpen_compl.eventually_mem u.regular,
      (D.x_analytic u.regular).continuousAt.norm.eventually_lt continuousAt_const
        (show ‖D.xFn u.z‖ < C by unfold C;linarith)] with t ht ht'
    exact ⟨ht,ht'.le⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha⟩ := exists_nat_ge (max C (max (K+1) (K/r)))
  filter_upwards [eventually_ge_atTop a] with b hb α β s L P c hc hs hv t ht
  have he := ha.trans (Nat.cast_le.mpr hb)
  obtain ⟨hC,hk,hd⟩ := (max_le_iff.mp he).imp_right max_le_iff.mp
  have ht' : ‖t‖ ≤ 1 := ht.trans (exp_le_one_iff.mpr (by simp))
  have hh (z : ℂ) (hz : ‖z‖ ≤ K) : u.z+z*t ∉ D.L.lattice ∧ ‖D.xFn (u.z+z*t)‖ ≤ exp b := by
    have hr' : u.z+z*t ∈ Metric.ball u.z r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul]
      refine (mul_le_mul hz ht (norm_nonneg _) (by positivity)).trans_lt ?_
      rw [exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _),mul_comm]
      exact (div_lt_iff₀ hr).mp (hd.trans_lt (by linarith only [add_one_le_exp (b:ℝ)]))
    exact ⟨(h hr').1,((h hr').2.trans hC).trans (by linarith only [add_one_le_exp (b:ℝ)])⟩
  obtain ⟨hx,hx'⟩ := hh 1 (by simpa)
  rw [one_mul] at hx hx'
  obtain ⟨hy,hy'⟩ := hh s hs
  refine ⟨⟨hx,hy⟩,fun z hz => ?_⟩
  have hz' : ‖Complex.exp ((α+β*s)*t+z)‖ ≤ exp b := by
    rw [Complex.norm_exp,exp_le_exp]
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul]
    exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) ht').trans hv) hz).trans hk
  have hg {x : ℂ} (he : ‖x‖ ≤ exp b) : DiskBound (fun _ => x) 1 (exp b) :=
    ⟨zero_lt_one, fun _ _ => analyticAt_const, fun _ _ => he⟩
  have ho := hg (x:=1) (by rw [norm_one]; exact one_le_exp_iff.mpr (by positivity))
  obtain ⟨f,hf,he⟩ := homogenize c hc ho ho ho (hg hx') (hg hy') (hg hz')
  have hf' := he 0 _ _ _ (one_mul _).symm (one_mul _).symm (one_mul _).symm
  simp only [one_mul,one_pow] at hf'
  rw [offset,← hf']
  exact hf.bound _ (by simp)

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve CauchyJet Real Filter
open scoped Topology
noncomputable section

variable {L H : ℕ} {D : Curve} {u : D.Center} {c : Table L} {α β s t : ℂ}

theorem shift_formula (i : ℕ) {q : ℂ} (hq : q*(t-i) = s*t-i*D.tau)
    (h : regularRay D u q (t-i)) : regularRay D u s t ∧
    ray D c u.z α β s t = offset D u c α β q (t-i) (i*(α+β*D.tau-RatioLog.turn)) := by
  have hh : (i:ℂ) ∈ D.L.lattice := by
    simpa [nsmul_eq_mul, D.first] using D.L.lattice.nsmul_mem D.L.ω₁_mem_lattice i
  have hd : (i:ℂ)*D.tau ∈ D.L.lattice := by
    simpa only [nsmul_eq_mul,tau] using D.L.lattice.nsmul_mem D.L.ω₂_mem_lattice i
  have e₁ : u.z+(t-i) = (u.z+t)-i := by ring
  have e₂ : u.z+q*(t-i) = (u.z+s*t)-i*D.tau := by rw [hq]; ring
  have e₃ : (α+β*s)*t = ((α+β*q)*(t-i)+i*(α+β*D.tau-RatioLog.turn))+i*RatioLog.turn := by
    linear_combination -β*hq
  unfold regularRay at h
  rw [e₁,e₂] at h
  refine ⟨⟨fun h' => h.1 (D.L.lattice.sub_mem h' hh),fun h' => h.2 (D.L.lattice.sub_mem h' hd)⟩,?_⟩
  have he : Complex.exp ((i:ℂ)*RatioLog.turn) = 1 := by
    rw [Complex.exp_nat_mul,RatioLog.turn, Complex.exp_two_pi_mul_I,one_pow]
  rw [ray,offset,e₁,e₂,e₃,Complex.exp_add,he,mul_one]
  simp only [sub_eq_add_neg,D.x_add _ (D.L.lattice.neg_mem hh),D.x_add _ (D.L.lattice.neg_mem hd)]

private theorem offset_gap {X : ℝ} (f : ℂ → ℂ) (h : DiskBound f 1 X) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ ‖f 0‖ + 2*X*‖z‖ := by
  have hd : DiskBound (fun k => f k-f 0) 1 (2*X) :=
    ⟨zero_lt_one,fun k hk => (h.analytic k hk).sub analyticAt_const,fun k hk =>
      (norm_sub_le _ _).trans ((add_le_add (h.bound k hk) (h.bound 0 (by simp))).trans_eq (two_mul X).symm)⟩
  have he := disk_order hd (H:=1) (by intro j hj; simp [show j=0 by omega,coefficient]) hz
  simp only [pow_one,div_one] at he
  linarith only [he,norm_sub_norm_le (f z) (f 0)]

theorem inner_circle {M i : ℕ} {r δ X : ℝ} (hr : 0 < r) (hrd : r ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hi : i ≤ M) (ht : ‖t-(i:ℂ)‖ = r)
    (hl : ∀ q : ℂ, ‖q-s‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ δ → regularRay D u q z ∧
      ∀ x : ℂ, ‖x‖ ≤ 1 → ‖offset D u c α β q z x‖ ≤ X)
    (hz : ∀ q j, j < H → coefficient (ray D c u.z α β q) j = 0)
    (hs : (M:ℝ)*‖s-D.tau‖ ≤ r) (he : (M:ℝ)*‖α+β*D.tau-RatioLog.turn‖ ≤ r^H) :
    regularRay D u s t ∧ ‖ray D c u.z α β s t‖ ≤ (3*(X / δ^H))*r^H := by
  have hδ := hr.trans_le hrd
  let q := s+i*(s-D.tau)/(t-i)
  have hq : ‖q-s‖ ≤ 1 := by
    unfold q
    rw [add_sub_cancel_left,norm_div,norm_mul,Complex.norm_natCast,ht,div_le_iff₀ hr,one_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (norm_nonneg _)).trans hs
  have hq' : q*(t-i) = s*t-i*D.tau := by
    unfold q
    rw [add_mul,div_mul_cancel₀ _ (norm_pos_iff.mp (ht ▸ hr))]
    ring
  have hb := hl q hq
  have hreg := hb (t-i) (ht.le.trans hrd)
  obtain ⟨ha,hval⟩ := shift_formula (c:=c) (α:=α) (β:=β) i hq' hreg.1
  refine ⟨ha,?_⟩
  let f := offset D u c α β q (t-i)
  have hf : DiskBound f 1 X := ⟨zero_lt_one,fun k _ => offset_analytic ..,hreg.2⟩
  have hp : ‖(i:ℂ)*(α+β*D.tau-RatioLog.turn)‖ ≤ r^H := by
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (norm_nonneg _)).trans he
  have hg : DiskBound (ray D c u.z α β q) δ X :=
    ⟨hδ,fun z h => ray_analytic D u c α β q (hb z h).1,fun z h => by
      rw [←offset_zero]; exact (hb z h).2 0 (by simp)⟩
  have hv := disk_order hg (hz q) (ht.le.trans hrd)
  rw [ht] at hv
  rw [hval]
  refine (offset_gap f hf (hp.trans (pow_le_one₀ hr.le (hrd.trans hd)))).trans ?_
  rw [show f 0 = ray D c u.z α β q (t-i) from offset_zero ..]
  have hx' : X ≤ X / δ^H :=
    (le_div_iff₀ (pow_pos hδ _)).mpr (mul_le_of_le_one_right hx (pow_le_one₀ hδ.le hd))
  linarith only [hv,mul_le_mul hx' hp (norm_nonneg _) (by positivity)]

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve Real
noncomputable section

theorem slope_radius {D : Curve} {s : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hs : ‖s - D.tau‖ ≤ exp (-(32*gain n))) :
    ‖s - D.tau‖ ≤ 1 ∧ ((4*n:ℕ):ℝ) * ‖s-D.tau‖ ≤ exp (-(16*gain n)) := by
  have hg := le_gain hn
  have hp : 0 ≤ gain n := (Nat.cast_nonneg _).trans hg
  refine ⟨hs.trans (exp_le_one_iff.mpr (by linarith)),?_⟩
  have hb : ((4*n:ℕ):ℝ) ≤ exp (16*gain n) := by
    push_cast
    linarith only [hg,hp,add_one_le_exp (16*gain n)]
  calc
    _ ≤ exp (16*gain n) * exp (-(32*gain n)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem error_radius {n H : ℕ} (hn : 16 ≤ n) (hH : 1 ≤ H) :
    ((4*n:ℕ):ℝ) * exp (-((n:ℝ)^4 * (H:ℝ)^2)) ≤ exp (-(16*gain n))^H := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  let t := (n:ℝ)^2 * H
  have hi : (n:ℝ)^2 ≤ t := le_mul_of_one_le_right (by positivity) hH'
  have hv : 100 ≤ t := by nlinarith only [hn',hi]
  have ha : (n:ℝ) ≤ t := by nlinarith only [hn',hi]
  have hg : gain n ≤ 4*(n:ℝ)^2 := by
    unfold gain
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (log_le_self (show 0 ≤ 4*(n:ℝ) by positivity))
      (Nat.cast_nonneg (α:=ℝ) n)]
  have hh : (H:ℝ)*gain n ≤ 4*t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) H)]
  have he : ((4*n:ℕ):ℝ) ≤ exp (4*t) := by
    push_cast
    linarith only [ha,add_one_le_exp (4*t)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_nat_mul,exp_le_exp,show (n:ℝ)^4*(H:ℝ)^2=t^2 by unfold t;ring]
  nlinarith only [hh,hv]

theorem margins {b n L H : ℕ} (hb : 16 ≤ b) (hn : b^8 ≤ n) (hH : (L+1)*n^9 ≤ H) :
    b ≤ n ∧ 1 ≤ H ∧
    (H:ℝ)*(b:ℝ)^2 + 3*L*(1+(n:ℝ)^9) ≤ H*(n:ℝ)/2 ∧
    (H:ℝ)*(b:ℝ)^2 + 3*L*(1+b) + H*b + 2 ≤ H*(n:ℝ)/2 := by
  have hb' : b ≤ n := (Nat.le_self_pow (by decide) b).trans hn
  have hn' : 1 ≤ n^9 := one_le_pow₀ (show 1 ≤ n by omega)
  have hL : L+1 ≤ H := (Nat.le_mul_of_pos_right _ (by omega)).trans hH
  refine ⟨hb',by omega,?_⟩
  have hb'' : (16:ℝ) ≤ b := by exact_mod_cast hb
  have he : (b:ℝ)^3 ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right (show 1 ≤ b by omega) (by decide : 3 ≤ 8)).trans hn
  have hlarge : (b:ℝ)^2+4*b+8 ≤ (n:ℝ)/2 := by
    nlinarith only [he,hb'',mul_le_mul_of_nonneg_right hb'' (sq_nonneg (b:ℝ))]
  have hx : (L:ℝ)+1 ≤ H := by exact_mod_cast hL
  have hy : (L:ℝ)*(n:ℝ)^9 ≤ H := by
    exact_mod_cast (Nat.mul_le_mul_right (n^9) (Nat.le_succ L)).trans hH
  have hz := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α:=ℝ) H)
  constructor
  · nlinarith only [hx,hy,hz,Nat.cast_nonneg (α:=ℝ) H,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (Nat.cast_nonneg (α:=ℝ) b)]
  linarith only [hx,hz,Nat.cast_nonneg (α:=ℝ) H,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) b),hb'']

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve CauchyJet Real Filter RatioLog
noncomputable section

def radius (n : ℕ) : ℝ := 2*((4*n:ℕ):ℝ)^2

theorem fixed_clearance (D : Curve) (u : D.Center) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℂ), ‖s‖ ≤ K →
      DiskBound (fun t => Complex.exp (s*t)) (radius n) (exp ((n:ℝ)^9)) ∧
      ∃ g f : ℂ → ℂ, g 0 = 1 ∧ DiskBound g (radius n) (exp ((n:ℝ)^9)) ∧
        DiskBound f (radius n) (exp ((n:ℝ)^9)) ∧
        ∀ t, u.z+s*t ∉ D.L.lattice → f t = g t * D.xFn (u.z+s*t) := by
  obtain ⟨ρ,hρ,h⟩ := D.exists_clearance_off u.regular 1
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨k,hk⟩ := exists_nat_ge (max 1 (32*K))
  have hk' : 0 < k := by exact_mod_cast zero_lt_one.trans_le ((le_max_left ..).trans hk)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (2*k^4),eventually_ge_atTop 1] with n hn hn' hp s hs
  let N := k*n^2
  have hi : n ≤ N := (Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_left _ hk')
  have he : 2*N^4 ≤ n^9 := by
    rw [show 2*N^4 = 2*k^4*n^8 by unfold N;ring,pow_succ' n 8]
    exact Nat.mul_le_mul_right _ hn'
  have he' : (N:ℝ) ≤ (n:ℝ)^9 := by
    have := Nat.le_self_pow (by decide : 4 ≠ 0) N
    exact_mod_cast (show N ≤ n^9 by omega)
  have hR : 0 < radius n := by unfold radius;positivity
  have hl (z : ℂ) (hz : ‖z‖ ≤ radius n) : ‖s*z‖ ≤ N := by
    have hK := (norm_nonneg _).trans hs
    rw [norm_mul]
    refine (mul_le_mul hs hz (norm_nonneg _) hK).trans ?_
    unfold radius N
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ((le_max_right 1 (32*K)).trans hk) (sq_nonneg (n:ℝ))]
  refine ⟨⟨hR,fun _ _ => (analyticAt_const.mul analyticAt_id).cexp,fun z hz => ?_⟩,?_⟩
  · rw [Complex.norm_exp,exp_le_exp]
    exact (Complex.re_le_norm _).trans ((hl z hz).trans he')
  obtain ⟨f,g,hf,hg,hv,hw⟩ := hm _ (hn.trans hi)
  have h₀ := hw 0 (by simpa using hρ.le)
  have hg' : g 0 ≠ 0 := by intro h'; norm_num [h'] at h₀
  have hg'' : ‖(g 0)⁻¹‖ ≤ b (N^4) := by
    rw [norm_inv,←one_div,div_le_iff₀ (norm_pos_iff.mpr hg')]
    exact h₀
  have hB : b (N^4)*b (N^4) ≤ exp ((n:ℝ)^9) := by
    rw [←b_add,←two_mul]
    refine (b_mono he).trans ?_
    rw [←Nat.cast_pow,←mul_one ((n^9:ℕ):ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _
  have ht (t : ℂ) (h : ‖t‖ ≤ radius n) : ‖s*t‖ ≤ 16*(N:ℝ) :=
    (hl t h).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) N])
  have hh (q : ℂ → ℂ) (hq : DiskBound q (16*N) (b (N^4))) :
      DiskBound (fun t => (g 0)⁻¹*q (s*t)) (radius n) (exp ((n:ℝ)^9)) := by
    refine ⟨hR,fun t h => analyticAt_const.mul ((hq.analytic _ (ht t h)).comp (analyticAt_const.mul analyticAt_id)),
      fun t h => ?_⟩
    rw [norm_mul]
    exact (mul_le_mul hg'' (hq.bound _ (ht t h)) (norm_nonneg _) (b_pos _).le).trans hB
  refine ⟨_,_,by simp [hg'],hh g hg,hh f hf,fun t h => ?_⟩
  simp only [Curve.line,one_mul] at hv
  rw [hv _ h]
  ring

end
end ZilberPink.Schneider.ExpPeriod.Vector
