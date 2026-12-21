import ZilberPink.Elliptic.Interpolation
import ZilberPink.Elliptic.Parameters
import ZilberPink.Elliptic.SmallDisk

/-!
# A disk of regularity with bounds uniform in the elliptic curve
-/

namespace ZilberPink.Schneider

open Real Metric
noncomputable section

/-- The logarithmic bound and the negative logarithm of the radius
are linear in the same budget. The constant depends only on the
clearance of the center from the period lattice. -/
theorem uniform_displacement (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (D : Curve) (u : ℂ) (B : ℝ),
      |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im → ε ≤ infDist u D.L.lattice →
      1 ≤ B → ‖u‖ ≤ B → posLog ‖D.w‖ ≤ B →
      ∀ x : ℂ, ‖x‖ ≤ B * exp (-(A*B)) → u+x ∉ D.L.lattice ∧ ‖D.xFn (u+x)‖ ≤ exp (A*B) := by
  obtain ⟨C,hC,h⟩ := uniform_weierstrass
  let d := min 1 (ε/2)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  let K := (d^2)⁻¹ + 2*C
  have hK : 0 < K := by unfold K; positivity
  let A := d⁻¹ + K + 2
  have hA : 1 ≤ A := by unfold A; linarith [inv_pos.mpr hd]
  refine ⟨A,hA,?_⟩
  intro D u B hr hi hu hB hu' hw x hx
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hdx : ‖x‖ ≤ d := hx.trans (by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have ht : d⁻¹ * B ≤ exp (A*B) := calc
      _ ≤ A*B := by gcongr; unfold A; linarith
      _ ≤ _ := by linarith only [add_one_le_exp (A*B)]
    exact (inv_mul_le_iff₀ hd).mp ht)
  let t := infDist (u+x) D.L.lattice
  have ht : d ≤ t := by
    have he : infDist u D.L.lattice ≤ t + dist u (u+x) := infDist_le_infDist_add_dist
    rw [dist_eq_norm,show u-(u+x) = -x by abel, norm_neg] at he
    linarith only [he,hu,hdx,show d ≤ ε/2 from min_le_right ..]
  have ht' : t ≤ 2*B := by
    have he : t ≤ dist (u+x) 0 := infDist_le_dist_of_mem D.L.lattice.zero_mem
    rw [dist_zero_right] at he
    linarith only [he,norm_add_le u x,hu',hdx,hB,show d ≤ 1 from min_le_left ..]
  refine ⟨(D.L.isClosed_lattice.notMem_iff_infDist_pos ⟨0,D.L.lattice.zero_mem⟩).mpr (hd.trans_le ht),?_⟩
  have hl := (abs_le.mp (h D.L D.first hr hi (u+x))).2
  have hp : ‖D.L.weierstrassP (u+x)‖ ≤ K*B := by
    change _ - (t^2)⁻¹ ≤ C*t at hl
    unfold K
    linarith only [hl,inv_anti₀ (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le ht 2),
      mul_le_mul_of_nonneg_left ht' hC.le,le_mul_of_one_le_right (by positivity : 0 ≤ (d^2)⁻¹) hB]
  have hw' : ‖D.w‖ ≤ exp B :=
    (log_le_iff_le_exp (norm_pos_iff.mpr D.hw)).mp ((le_max_right ..).trans hw)
  rw [Curve.xFn,norm_mul,norm_pow]
  calc
    _ ≤ (exp B)^2 * exp (K*B) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw' 2)
        (hp.trans (by linarith only [add_one_le_exp (K*B)])) (norm_nonneg _) (by positivity)
    _ = exp ((2+K)*B) := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold A; linarith [inv_pos.mpr hd]) hb.le)

open CauchyJet

/-- Higher-order Schwarz estimate in a closed disk. -/
theorem disk_order {f : ℂ → ℂ} {R S : ℝ} (hf : DiskBound f R S)
    {H : ℕ} (hz : ∀ j < H, coefficient f j = 0) {t : ℂ} (ht : ‖t‖ ≤ R) :
    ‖f t‖ ≤ (S / R^H) * ‖t‖^H := by
  obtain ⟨g,_,he,hg⟩ := remove_zero (hf.analytic 0 (by simpa using hf.pos.le)) hz
  have hgd : DifferentiableOn ℂ g (closedBall 0 R) := fun z hx =>
    (hg z (hf.analytic z (mem_closedBall_zero_iff.mp hx))).differentiableAt.differentiableWithinAt
  have hb : ‖g t‖ ≤ S / R^H := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
    · intro z hz'
      have h : ‖z‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz')
      have h' := hf.bound z h.le
      rw [he, norm_mul, norm_pow,h] at h'
      exact (le_div_iff₀ (pow_pos hf.pos _)).mpr (by rw [mul_comm]; exact h')
    rw [closure_ball _ hf.pos.ne']
    exact mem_closedBall_zero_iff.mpr ht
  rw [he,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

namespace Curve

variable {L : ℕ} {D E : Curve} {c : Table L} {u v α β s t : ℂ}

theorem RayRegular.analytic {a : ℂ} {f g : ℂ → ℂ}
    (h : RayRegular D E u v α β (f a) (g a))
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun z => D.ray E c u v α β (f z) (g z)) a := by
  have hx := (D.x_analytic h.1).comp_of_eq (analyticAt_const.fun_add hg) rfl
  have hy := (D.x_analytic h.2.1).comp_of_eq (analyticAt_const.fun_add (hf.fun_mul hg)) rfl
  have hz := (E.x_analytic h.2.2).comp_of_eq
    (analyticAt_const.fun_add ((analyticAt_const.fun_add (analyticAt_const.fun_mul hf)).fun_mul hg)) rfl
  unfold ray planeValue
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => (((analyticAt_const.mul (hx.pow _)).mul (hy.pow _)).mul (hz.pow _))

theorem uniform_ray_disk (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {D E : Curve} {u v α β s : ℂ} {B K : ℝ} {L : ℕ} (c : Table L),
      (∀ i j k, ‖(c i j k:ℂ)‖ ≤ exp K) → RayBounds D E u v α β s ε B →
      ∀ t : ℂ, ‖t‖ ≤ exp (-(A*B)) →
        RayRegular D E u v α β s t ∧ ‖D.ray E c u v α β s t‖ ≤ exp (K+3*L*(1+A*B)) := by
  obtain ⟨A,hA,h⟩ := uniform_displacement ε hε
  refine ⟨A, hA, ?_⟩
  intro D E u v α β s B K L c hc hb t ht
  let R := exp (-(A*B))
  have hp : 0 < B := zero_lt_one.trans_le hb.one
  have hu := h D u B hb.re₁ hb.im₁ hb.dist₁ hb.one hb.start₁ hb.scale₁
  have hv := h E v B hb.re₂ hb.im₂ hb.dist₂ hb.one hb.start₂ hb.scale₂
  have hh (b : ℂ) (he : ‖b‖ ≤ B) : ‖b*t‖ ≤ B*R := by
    rw [norm_mul]; exact mul_le_mul he ht (norm_nonneg _) hp.le
  obtain ⟨h₁,hx⟩ := hu t (ht.trans (le_mul_of_one_le_left (exp_pos _).le hb.one))
  obtain ⟨h₂,hy⟩ := hu _ (hh s hb.slope)
  obtain ⟨h₃,hz⟩ := hv _ (hh _ hb.speed)
  refine ⟨⟨h₁,h₂,h₃⟩,?_⟩
  have hk {z : ℂ} (he : ‖z‖ ≤ exp (A*B)) : DiskBound (fun _ => z) 1 (exp (A*B)) :=
    ⟨zero_lt_one, fun _ _ => analyticAt_const, fun _ _ => he⟩
  have ho := hk (z := 1) (by rw [norm_one]; exact (one_le_exp_iff).mpr (by positivity))
  obtain ⟨f,hf,he⟩ := homogenize c hc ho ho ho (hk hx) (hk hy) (hk hz)
  have ht' := he 0 _ _ _ (one_mul _).symm (one_mul _).symm (one_mul _).symm
  simp only [one_mul,one_pow] at ht'
  rw [ray,← ht']
  exact hf.bound _ (by simp)

end Curve

end
end ZilberPink.Schneider

/-!
## Estimates on the circles around translated zeros

A change of slope preserves the full order of vanishing when all
slopes have vanishing jets. For a single slope close to the period,
the change instead costs a first-order error in that slope.
-/

namespace ZilberPink.Schneider.Curve

open CauchyJet Real
noncomputable section
variable {D E : Curve} {u v α β s t : ℂ} {L H : ℕ} {c : Table L}

private theorem regular_translate (hp : α + β*D.tau = 1) (i : ℕ) (ht : t ≠ (i:ℂ))
    (h : RayRegular D E u v α β (s + i*(s-D.tau)/(t-i)) (t-i)) :
    RayRegular D E u v α β s t := by
  let q := s + i*(s-D.tau)/(t-i)
  have hq : q*(t-i) = s*t - i*D.tau := by
    unfold q
    rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
    ring
  have hh (F : Curve) : (i:ℂ) ∈ F.L.lattice := by
    simpa [nsmul_eq_mul, F.first] using F.L.lattice.nsmul_mem F.L.ω₁_mem_lattice i
  have hd : (i:ℂ)*D.tau ∈ D.L.lattice := by
    simpa only [nsmul_eq_mul,tau] using D.L.lattice.nsmul_mem D.L.ω₂_mem_lattice i
  have e₁ : u+(t-i) = (u+t)-i := by ring
  have e₂ : u+q*(t-i) = (u+s*t)-i*D.tau := by rw [hq]; ring
  have e₃ : v+(α+β*q)*(t-i) = v+(α+β*s)*t-i := by linear_combination β*hq - (i:ℂ)*hp
  change RayRegular D E u v α β q (t-i) at h
  unfold RayRegular at h
  rw [e₁,e₂,e₃] at h
  exact ⟨fun h' => h.1 (D.L.lattice.sub_mem h' (hh D)),
    fun h' => h.2.1 (D.L.lattice.sub_mem h' hd), fun h' => h.2.2 (E.L.lattice.sub_mem h' (hh E))⟩

private theorem argument_shift {M i : ℕ} {r X : ℝ} (hr : 0 < r) (hi : i ≤ M)
    (ht : ‖t-(i:ℂ)‖ = r) (hs : (M:ℝ)*‖s-D.tau‖ ≤ X*r) :
    ‖(i:ℂ)*(s-D.tau)/(t-i)‖ ≤ X := by
  rw [norm_div, norm_mul, Complex.norm_natCast, ht, div_le_iff₀ hr]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (norm_nonneg _)).trans hs

private theorem slope_error {X : ℝ} {q : ℂ}
    (hs : ∀ b : ℂ, ‖b‖ ≤ 1 →
      RayRegular D E u v α β (s+b) t ∧ ‖D.ray E c u v α β (s+b) t‖ ≤ X)
    (hq : ‖q‖ ≤ 1) :
    ‖D.ray E c u v α β (s+q) t‖ ≤ ‖D.ray E c u v α β s t‖ + 2*X*‖q‖ := by
  let f := fun b => D.ray E c u v α β (s+b) t
  have h0 : ‖f 0‖ ≤ X := (hs 0 (by simp)).2
  have hf : DiskBound (fun b => f b - f 0) 1 (2*X) := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · intro z hz
      exact ((hs z hz).1.analytic (f := fun z => s+z) (g := fun _ => t)
        (analyticAt_const.fun_add analyticAt_id) analyticAt_const).sub analyticAt_const
    intro z hz
    exact (norm_sub_le _ _).trans ((add_le_add (hs z hz).2 h0).trans_eq (two_mul X).symm)
  have hz : ∀ j < 1, coefficient (fun b => f b - f 0) j = 0 := by
    intro j hj
    have : j = 0 := by omega
    simp [this,coefficient]
  have he := disk_order hf hz hq
  simp only [pow_one,div_one,f,add_zero] at he
  linarith only [he,norm_sub_norm_le (D.ray E c u v α β (s+q) t) (D.ray E c u v α β s t)]

/-- On an inner circle, the ordinary one-variable Schwarz lemma suffices.
No transverse derivatives of order `H` are taken. -/
theorem inner_circle {M i : ℕ} {r δ X : ℝ} (hr : 0 < r) (hrd : r ≤ δ) (hd : δ ≤ 1)
    (hX : 0 ≤ X) (hp : α + β*D.tau = 1) (hi : i ≤ M) (ht : ‖t-(i:ℂ)‖ = r)
    (hl : ∀ b : ℂ, ‖b‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ δ →
      RayRegular D E u v α β (s+b) z ∧ ‖D.ray E c u v α β (s+b) z‖ ≤ X)
    (hz : ∀ j < H, coefficient (D.ray E c u v α β s) j = 0)
    (hs : (M:ℝ)*‖s-D.tau‖ ≤ r)
    (hh : (∀ p j, j < H → coefficient (D.ray E c u v α β p) j = 0) ∨
      (M:ℝ)*‖s-D.tau‖ ≤ r^(H+1)) :
    RayRegular D E u v α β s t ∧ ‖D.ray E c u v α β s t‖ ≤ (3*(X / δ^H))*r^H := by
  have hδ := hr.trans_le hrd
  have hne : t ≠ (i:ℂ) := by intro he; simp [he] at ht; linarith
  let q := (i:ℂ)*(s-D.tau)/(t-i)
  have hq : ‖q‖ ≤ 1 := argument_shift hr hi ht (by rwa [one_mul])
  have ht' : ‖t-(i:ℂ)‖ ≤ δ := ht.le.trans hrd
  have hy (b : ℂ) (hb : ‖b‖ ≤ 1) : DiskBound (D.ray E c u v α β (s+b)) δ X :=
    ⟨hδ,fun z h => (hl b hb z h).1.analytic (f := fun _ => s+b) (g := id) analyticAt_const analyticAt_id,
      fun z h => (hl b hb z h).2⟩
  refine ⟨regular_translate hp i hne (hl q hq _ ht').1, ?_⟩
  rw [ray_translate D E c u v α β s t hp i hne]
  change ‖D.ray E c u v α β (s+q) (t-i)‖ ≤ _
  rcases hh with ha|ha
  · have hv := disk_order (hy q hq) (ha (s+q)) ht'
    rw [ht] at hv
    linarith only [hv, norm_nonneg (D.ray E c u v α β (s+q) (t-i))]
  have hd' := hy 0 (by simp)
  rw [add_zero] at hd'
  have hv := disk_order hd' hz ht'
  rw [ht] at hv
  have he := slope_error (fun b hb => hl b hb _ ht') hq
  have hq' : ‖q‖ ≤ r^H := argument_shift hr hi ht (by rwa [← pow_succ])
  have hX' : X ≤ X / δ^H :=
    (le_div_iff₀ (pow_pos hδ _)).mpr (mul_le_of_le_one_right hX (pow_le_one₀ hδ.le hd))
  have hg := mul_le_mul hX' hq' (norm_nonneg _) (by positivity)
  linarith only [hv,he,hg]

/-- The logarithm of the scale controlling the interpolation gain. -/
def gain (n : ℕ) := (n:ℝ) * log (4*n:ℕ)

theorem le_gain {n : ℕ} (hn : 1 ≤ n) : (n:ℝ) ≤ gain n := by
  have he : (4:ℝ) ≤ (4*n:ℕ) := by exact_mod_cast (show 4 ≤ 4*n by omega)
  unfold gain
  exact le_mul_of_one_le_right (by positivity)
    ((le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_three]))

theorem gain_power {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (((4*n:ℕ):ℝ)^(j*n))⁻¹ = exp (-((j:ℝ)*gain n)) := by
  rw [gain, ← mul_assoc, ← Nat.cast_mul, exp_neg, exp_nat_mul, exp_log (by positivity)]

/-- Uniform interpolation for either an identity to order `H` on
every line or one such identity along a very close approximation. -/
theorem uniform_jet_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {D E : Curve} {u v α β s : ℂ} {L n H : ℕ} {K B : ℝ} (c : Table L),
      1 ≤ n → 0 ≤ K → (∀ i j k, ‖(c i j k:ℂ)‖ ≤ exp K) →
      (∀ b : ℂ, ‖b‖ ≤ 1 → RayBounds D E u v α β (s+b) ε B) →
      α+β*D.tau = 1 →
      (∀ j < H, coefficient (D.ray E c u v α β s) j = 0) →
      A*B ≤ n → K + A*(L+1)*(B*(2*((4*n:ℕ):ℝ)^2))^3 ≤ (H:ℝ)*n/2 →
      K + 3*L*(1+A*B) + H*(A*B) + 2 ≤ (H:ℝ)*n/2 →
      let r := exp (-(16*gain n))
      ((4*n:ℕ):ℝ)*‖s-D.tau‖ ≤ r →
      ((∀ p j, j < H → coefficient (D.ray E c u v α β p) j = 0) ∨
          ((4*n:ℕ):ℝ)*‖s-D.tau‖ ≤ r^(H+1)) →
      ‖coefficient (D.ray E c u v α β s) H‖ ≤ exp (-((H:ℝ)*gain n)) := by
  obtain ⟨A,hA,ha⟩ := uniform_ray_interpolation ε hε
  obtain ⟨U,hU,hu⟩ := uniform_ray_disk ε hε
  refine ⟨max A U, hU.trans (le_max_right ..), ?_⟩
  intro D E u v α β s L n H K B c hn hK hc hb hp hz hab hout hin r hr hq
  have hs := hb 0 (by simp)
  rw [add_zero] at hs
  have hB : 0 ≤ B := zero_le_one.trans hs.one
  have hu' : U*B ≤ max A U * B := mul_le_mul_of_nonneg_right (le_max_right ..) hB
  have hr' : ((((4*n:ℕ):ℝ)^(4*(4*n))))⁻¹ = r := by
    rw [show 4*(4*n) = 16*n by omega, gain_power hn]
    rfl
  have hδ : r ≤ exp (-(U*B)) := exp_le_exp.mpr
    (by linarith only [hu',hab,le_gain hn,Nat.cast_nonneg (α := ℝ) n])
  have hx : 3 * (exp (K+3*L*(1+U*B)) / exp (-(U*B))^H) ≤ exp ((H:ℝ)*n/2) := by
    calc
      _ ≤ exp 2 * (exp (K+3*L*(1+U*B)) / exp (-(U*B))^H) := by gcongr; linarith only [add_one_le_exp 2]
      _ = exp (K + 3*L*(1+U*B) + H*(U*B) + 2) := by
        rw [← exp_nat_mul, ← exp_sub, ← exp_add]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (le_trans (by gcongr) hin)
  rw [← gain_power hn]
  apply ha hs hn hK c hc _ hz
  · intro i _ hi t ht
    rw [hr'] at ht
    obtain ⟨hreg,hv⟩ := inner_circle (show 0 < r from exp_pos _) hδ
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (exp_pos _).le hp hi ht
      (fun b hb' => hu c hc (hb b hb')) hz hr hq
    refine ⟨hreg,?_⟩
    rw [hr', Nat.cast_mul]
    exact hv.trans (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [Nat.cast_mul H n]
  refine le_trans ?_ hout
  gcongr
  exact le_max_left ..

end
end ZilberPink.Schneider.Curve

/-!
## Arithmetic approximation from the first surviving jet

A first nonzero polynomial in the slope would give an unusually
close algebraic approximation to the period. The cost bound for
the approximant does not grow linearly in the stopping order.
-/

namespace ZilberPink.Schneider.Curve

open Real CauchyJet Precision.LineApprox
noncomputable section

theorem RayBounds.mono {D E : Curve} {u v α β s : ℂ} {ε B C : ℝ}
    (h : RayBounds D E u v α β s ε B) (he : B ≤ C) : RayBounds D E u v α β s ε C :=
  ⟨h.one.trans he,h.re₁,h.im₁,h.re₂,h.im₂,h.scale₁.trans he,h.scale₂.trans he,h.dist₁,h.dist₂,
    h.start₁.trans he,h.start₂.trans he,h.slope.trans he,h.speed.trans he⟩

theorem RayBounds.left_self {D E : Curve} {u v α β s : ℂ} {ε B : ℝ}
    (h : RayBounds D E u v α β s ε B) : RayBounds D D u u 1 0 s ε B :=
  ⟨h.one,h.re₁,h.im₁,h.re₁,h.im₁,h.scale₁,h.scale₁,h.dist₁,h.dist₁,h.start₁,h.start₁,
    h.slope,by simpa using h.one⟩

private theorem slope_disk {D : Curve} {s : ℂ} {n : ℕ} (hn : 1 ≤ n)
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

theorem uniform_slope_disk (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ {D E : Curve} {u v α β : ℂ} {b n L H : ℕ} (c : Table L),
      16 ≤ b → A ≤ b → b^8 ≤ n → (L+1)*n^7 ≤ H →
      (∀ i j k, ‖(c i j k:ℂ)‖ ≤ exp ((H:ℝ)*(b:ℝ)^2)) →
      (∀ s : ℂ, ‖s-D.tau‖ ≤ 2 → RayBounds D E u v α β s ε b) →
      α+β*D.tau = 1 → (∀ s j, j < H → coefficient (D.ray E c u v α β s) j = 0) →
      ∀ s : ℂ, ‖s-D.tau‖ ≤ exp (-(32*gain n)) →
        ‖s‖ ≤ b ∧ ‖coefficient (D.ray E c u v α β s) H‖ ≤ exp (-((H:ℝ)*gain n)) := by
  obtain ⟨A,hA,h⟩ := uniform_jet_bound ε hε
  refine ⟨A,?_⟩
  intro D E u v α β b n L H c hb ha hn hl hc hdata hp hz s hs
  have hn' : 1 ≤ n := (one_le_pow₀ (show 1 ≤ b by omega)).trans hn
  obtain ⟨hj,hr⟩ := slope_disk hn' hs
  have hd (x : ℂ) (hx : ‖x‖ ≤ 1) : RayBounds D E u v α β (s+x) ε b := by
    apply hdata
    rw [show s+x-D.tau = (s-D.tau)+x by abel]
    linarith only [norm_add_le (s-D.tau) x,hj,hx]
  obtain ⟨h₁,h₂,h₃⟩ := Parameters.margins hb hA ha le_rfl hn hl
  exact ⟨(hdata _ (by linarith only [hj])).slope,
    h c hn' (by positivity) hc hd hp (hz s) h₁ h₂ h₃ hr (.inl hz)⟩

/-- The disk estimate may lose an exponential factor from the other
embeddings. A sufficiently large interpolation scale still gives a
root whose arithmetic cost is polynomial in the original budget. -/
theorem approximation_of_disk {b n H : ℕ} (hb : 512 ≤ b) (hn : b^16 ≤ n) (hH : 0 < H)
    {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℂ} (hsize : Precision.LineApprox.size p ≤ (b:ℝ)^4 * H)
    (hv : ∀ s : ℂ, ‖s-t‖ ≤ exp (-(32*gain n)) →
      ‖(poly p).eval s‖ ≤ exp (-((H:ℝ)*gain n)) * exp ((b:ℝ)^4 * H)) :
    ∃ (β : ℂ) (d : ℕ), ‖β-t‖ ≤ exp (-(gain n/(8*(b:ℝ)^4))) ∧
      RatioLog.Bounded β d d ∧ (d:ℝ) ≤ 2048 * Module.finrank ℚ Precision.Gaussian.field * (b:ℝ)^4 := by
  have hb' : (512:ℝ) ≤ b := by exact_mod_cast hb
  have hn' : 1 ≤ n := (one_le_pow₀ (show 1 ≤ b by omega)).trans hn
  have hg : (b:ℝ)^16 ≤ gain n := (show (b:ℝ)^16 ≤ n by exact_mod_cast hn).trans (le_gain hn')
  let B := (b:ℝ)^4
  let R := gain n / 4
  have hB : 2097152 < B :=
    (by norm_num : (2097152:ℝ) < 512^4).trans_le (pow_le_pow_left₀ (by positivity) hb' _)
  have he : B^4 ≤ gain n := by unfold B; rwa [← pow_mul]
  have hR : 524288*B^3 < R := by
    unfold R
    linarith only [he, mul_lt_mul_of_pos_right hB (show 0 < B^3 by positivity)]
  have hl : B ≤ R := by
    have hi : B ≤ B^3 := le_self_pow₀ (by linarith) (by decide)
    linarith
  have hh (s : ℂ) (hs : ‖s-t‖ ≤ exp (-(128*R))) : ‖(poly p).eval s‖ ≤ exp (-(R*H)) := by
    rw [show 128*R = 32*gain n by unfold R; ring] at hs
    refine (hv s hs).trans ?_
    rw [← exp_add, exp_le_exp]
    change -((H:ℝ)*gain n)+B*H ≤ -(R*H)
    have ht : B + R ≤ gain n := by unfold R at *; linarith
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H)]
  obtain ⟨β,d,hd,hβ,hc⟩ := RootCluster.bounded_of_small_disk hp (by positivity) (by positivity) hR hsize hh
  refine ⟨β,d,?_,hβ,hc⟩
  rwa [show R/(2*B) = gain n/(8*(b:ℝ)^4) by unfold R B; ring] at hd

end
end ZilberPink.Schneider.Curve
