import ZilberPink.EllipticPeriods.Trajectory
import ZilberPink.SchneiderGrid
import ZilberPink.SchneiderGridProduct
import ZilberPink.RatioLogCusp
import ZilberPink.SchneiderClearedJets

namespace ZilberPink.Schneider.ExpPeriod.Germ

open RatioLog Legendre.AtInfinity Polynomial
noncomputable section

variable (A : Germ) {D : ℕ} {c : Grid D → ℤ} {β : ℂ}

theorem signal_grid (c : Grid D → ℤ) (β : ℂ) :
    A.signal c β = fun t => value (gridPoly c) (Complex.exp t) (A.x (β*t)) := by
  funext t
  rw [signal,gridPoly,value,eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_monomial]
  change _ = (monomial i.2.val (c i:ℂ)).eval (A.x (β*t)) * _
  rw [eval_monomial]
  ring

theorem nonzero_signal (hβ : β ≠ 0) (hc : c ≠ 0) :
    ∃ r ≤ (D+2)^6, CauchyJet.coefficient (A.signal c β) r ≠ 0 := by
  obtain ⟨r,hr,he⟩ := multiplicity A.L A.regular one_ne_zero
    (mul_ne_zero A.hw hβ) (pow_ne_zero 2 A.hw) D (gridPoly c)
    (grid_nonzero c hc) (grid_degree c).1 (grid_degree c).2
  refine ⟨r,hr,?_⟩
  rw [CauchyJet.coefficient,smul_eq_mul,signal_grid]
  refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))) ?_
  simpa only [one_mul,mul_assoc,x] using he

end
end ZilberPink.Schneider.ExpPeriod.Germ

/-!
# Clearing the periodic signal on expanding disks

The exponential needs no denominator. The Weierstrass coordinate
is cleared by the product over the lattice poles near the disk.
Both factors have identical germs at integer nodes after rescaling
the variable by the exponential period.
-/

namespace ZilberPink.Schneider.ExpPeriod.Germ

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

private theorem exponential_bound :
    ∀ᶠ S : ℕ in atTop, DiskBound (fun z => Complex.exp (turn*z)) (16*S) (b (S^4)) := by
  obtain ⟨d,hd⟩ := exists_nat_ge (Real.exp (‖turn‖*16))
  have hb : Real.exp (‖turn‖*16) ≤ b d := by
    apply hd.trans
    unfold b
    exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop d] with S hS hd
  refine ⟨by positivity,fun _ _ => (analyticAt_const.mul analyticAt_id).cexp,fun z hz => ?_⟩
  rw [Complex.norm_exp]
  have hu : (turn*z).re ≤ S*(‖turn‖*16) := by
    calc
      _ ≤ ‖turn*z‖ := Complex.re_le_norm _
      _ ≤ ‖turn‖*(16*S) := by rw [norm_mul];gcongr
      _ = _ := by ring
  calc
    _ ≤ Real.exp (S*(‖turn‖*16)) := Real.exp_le_exp.mpr hu
    _ ≤ b (d*S) := by rw [Real.exp_nat_mul,b_mul];gcongr
    _ ≤ b (S^4) := b_mono ((Nat.mul_le_mul_right S hd).trans
      (by rw [←pow_two];exact Nat.pow_le_pow_right hS (by decide)))

variable (A : Germ) {γ : ℂ}

theorem periodic_grid (hω : A.w*γ*turn ∈ A.L.lattice) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ S : ℕ in atTop, ∀ (m L H : ℕ) (c : Grid L → ℤ),
      L*L ≤ 2^m → (∀ i, ‖(c i:ℂ)‖ ≤ b H) → ∃ f g : ℂ → ℂ,
        DiskBound f (16*S) (b (H+m+2*L*S^4)) ∧ DiskBound g (16*S) (b (2*L*S^4)) ∧
        (∀ z, ‖z‖ ≤ ρ → 1 ≤ b (2*L*S^4)*‖g z‖) ∧
        ∀ i : ℕ, i < S → shift f i =ᶠ[𝓝 0] fun z => shift g i z * A.signal c γ (turn*z) := by
  let D : Scaled := ⟨A.L,A.w⟩
  let ω := A.w*γ*turn
  obtain ⟨ρ,hρ,h⟩ := D.exists_clearance_off A.regular ω
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h,exponential_bound] with S hS hf m L H c hL hc
  obtain ⟨a,d,ha,hd,hval,hgap⟩ := hS
  have hg : DiskBound (fun _ : ℂ => (1:ℂ)) (16*S) (b (S^4)) :=
    ⟨hf.pos,fun _ _ => analyticAt_const,fun _ _ => by rw [norm_one];exact b_one _⟩
  have hb := gridDenominator L hg hd (fun _ _ => by rw [norm_one,mul_one];exact b_one _) hgap
  refine ⟨_,_,gridProduct_le hL hc hf hg ha hd,hb.1,hb.2,fun i _ => ?_⟩
  have hi : (i:ℂ)*ω ∈ D.L.lattice := by simpa only [nsmul_eq_mul] using D.L.lattice.nsmul_mem hω i
  filter_upwards [ExpPeriod.regular A.L A.regular ω] with z hz
  have hp : A.u+ω*(i+z) = (A.u+ω*z)+i*ω := by ring
  have hr : A.u+ω*(i+z) ∉ D.L.lattice := by
    rw [hp]
    exact fun h => hz (by simpa [D] using D.L.lattice.sub_mem h hi)
  have he : Complex.exp (turn*(i+z)) = Complex.exp (turn*z)*1 := by
    rw [mul_add,mul_comm turn (i:ℂ),Complex.exp_add,Complex.exp_nat_mul,
      show Complex.exp turn = 1 from Complex.exp_two_pi_mul_I,one_pow,one_mul,mul_one]
  have he' : a (i+z) = A.x (γ*(turn*z)) * d (i+z) := by
    rw [hval _ hr,Scaled.line,hp,D.x_add _ hi]
    simp only [Scaled.xFn,D,ω,x,mul_assoc]
  exact gridProduct_eq (f:=fun z => Complex.exp (turn*z)) (g:=fun _ => 1) (z:=i+z) he he'

end
end ZilberPink.Schneider.ExpPeriod.Germ

namespace ZilberPink.Schneider.ExpPeriod.Germ

open Filter RatioLog CauchyJet
open scoped Topology
noncomputable section

theorem coefficient_dilate {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) (n : ℕ) :
    coefficient (fun t => f (a*t)) n = a^n*coefficient f n := by
  have ht : Tendsto (fun t : ℂ => a*t) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℂ => a*t) 0 by fun_prop).tendsto
  have he : iteratedDeriv n (fun t => f (a*t)) 0 = a^n*iteratedDeriv n f 0 := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      have h : deriv (fun t => f (a*t)) =ᶠ[𝓝 0] fun t => a * deriv f (a*t) := by
        filter_upwards [ht.eventually hf.eventually_analyticAt] with t h
        exact ((h.differentiableAt.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul a)).congr_deriv (by ring)).deriv
      rw [iteratedDeriv_succ',iteratedDeriv_succ',(h.iteratedDeriv n).eq_of_nhds,
        iteratedDeriv_const_mul_field,ih hf.deriv,pow_succ',mul_assoc]
  simp only [coefficient,smul_eq_mul,he]
  ring

variable (D : Germ) {m H L : ℕ}

def wave (z : ℂ) := Complex.exp (turn*z)
def line (β z : ℂ) := D.x (β*(turn*z))
def stretch (c : Grid L → ℤ) (β z : ℂ) := D.signal c β (turn*z)

theorem analytic_stretch (c : Grid L → ℤ) (β : ℂ) : AnalyticAt ℂ (D.stretch c β) 0 :=
  (D.analytic_signal c β).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero turn)

theorem stretch_coeff (c : Grid L → ℤ) (β : ℂ) (n : ℕ) :
    coefficient (D.stretch c β) n = turn^n*coefficient (D.signal c β) n :=
  coefficient_dilate (D.analytic_signal c β) turn n

theorem line_disk_gap (γ : ℂ) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ B ∧ DiskBound wave ρ B ∧
      ∀ β : ℂ, ‖β-γ‖ ≤ 1 → DiskBound (D.line β) ρ B ∧
        ∀ z : ℂ, ‖z‖ ≤ ρ → ‖D.line β z - D.line γ z‖ ≤ B*‖β-γ‖ := by
  let X : ℂ → ℂ := fun z => D.x (turn*z)
  have hX : AnalyticAt ℂ X 0 :=
    (D.x_analytic (z:=0) (by simpa using D.regular)).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero turn)
  have hW (z : ℂ) : AnalyticAt ℂ wave z := analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  have he (β z : ℂ) : D.line β z = X (β*z) := by unfold X line; rw [mul_left_comm]
  obtain ⟨K,U,hU,hK⟩ := hX.hasStrictFDerivAt.exists_lipschitzOnWith
  let B := 2 + ‖X 0‖ + K
  have hb : 1 < B := by unfold B;linarith [norm_nonneg (X 0),K.coe_nonneg]
  have hb' : (K:ℝ) ≤ B := by unfold B; linarith [norm_nonneg (X 0)]
  have hm : ∀ᶠ z in 𝓝 (0:ℂ), ‖wave z‖ ≤ B ∧ AnalyticAt ℂ X z ∧ ‖X z‖ ≤ B ∧ z ∈ U := by
    have hv : ‖X 0‖ < B := by unfold B; linarith [K.coe_nonneg]
    have hw : ‖wave 0‖ < B := by simpa [wave] using hb
    filter_upwards [(hW 0).continuousAt.norm.eventually_lt continuousAt_const hw,
      hX.eventually_analyticAt,hX.continuousAt.norm.eventually_lt continuousAt_const hv,hU] with t hw ht ht' ht''
    exact ⟨hw.le,ht,ht'.le,ht''⟩
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hm
  let R := 1 + ‖γ‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let ρ := min 1 (r/(2*R))
  have hp : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hp' : ρ ≤ 1 := min_le_left _ _
  have hloc (α : ℂ) (ha : ‖α‖ ≤ R) (z) (hz : ‖z‖ ≤ ρ) : α*z ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff,norm_mul]
    refine (mul_le_mul ha (hz.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [show R*(r/(2*R)) = r/2 by field_simp]
    exact half_lt_self hr
  have hd (α : ℂ) (ha : ‖α‖ ≤ R) : DiskBound (D.line α) ρ B := by
    rw [show D.line α = fun z => X (α*z) from funext (he α)]
    exact ⟨hp,fun z hz => (hh (hloc α ha z hz)).2.1.comp (analyticAt_const.mul analyticAt_id),
      fun z hz => (hh (hloc α ha z hz)).2.2.1⟩
  have hd' : DiskBound wave ρ B := ⟨hp,fun z _ => hW z,fun z hz => by
    simpa using (hh (hloc 1 (by simpa) z hz)).1⟩
  refine ⟨ρ,B,hp,hp',hb.le,hd',fun β hβ => ?_⟩
  have hβ' : ‖β‖ ≤ R := by
    rw [← sub_add_cancel β γ]
    exact (norm_add_le _ _).trans (add_le_add_left hβ _)
  refine ⟨hd β hβ',fun z hz => ?_⟩
  have hτ : ‖γ‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have h := hK.dist_le_mul _ (hh (hloc β hβ' z hz)).2.2.2 _ (hh (hloc _ hτ z hz)).2.2.2
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,← he,← he] at h
  exact h.trans (mul_le_mul hb' (mul_le_of_le_one_right (norm_nonneg _) (hz.trans hp'))
    (by positivity) (by positivity))

theorem signal_gap {γ β : ℂ} {ρ B : ℝ} {c : Grid L → ℤ}
    (hB : 1 ≤ B) (hb : 2*B ≤ b m) (hL : L*L ≤ 2^m) (hc : ∀ i, ‖(c i:ℂ)‖ ≤ b H)
    (h₁ : DiskBound (wave) ρ B) (h₂ : DiskBound (D.line β) ρ B)
    (h₃ : DiskBound (D.line γ) ρ B)
    (hd : ∀ z, ‖z‖ ≤ ρ → ‖D.line β z - D.line γ z‖ ≤ B*‖β-γ‖) :
    DiskBound (fun z => D.stretch c γ z - D.stretch c β z) ρ
      (b (H+2*m*(L+1))*‖β-γ‖) := by
  have hp : B ≤ b m := by linarith
  have ha (δ : ℂ) (hδ : DiskBound (D.line δ) ρ B) (z) (hz : ‖z‖ ≤ ρ) :
      AnalyticAt ℂ (D.stretch c δ) z :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (((h₁.analytic z hz).pow i.1.val).mul ((hδ.analytic z hz).pow i.2.val))
  refine ⟨h₁.pos,fun z hz => (ha _ h₃ z hz).sub (ha _ h₂ z hz),fun z hz => ?_⟩
  have hk {U : ℝ} (hU : 0 ≤ U) (he : U ≤ b m) (j : Fin L) : U^j.val ≤ b (m*L) := by
    rw [b_mul]
    exact (pow_le_pow_left₀ hU he _).trans (pow_le_pow_right₀ (b_one _) j.isLt.le)
  have hw (j : Fin L) : ‖D.line γ z ^ j.val - D.line β z ^ j.val‖ ≤
      b (m*L) * (b m * ‖β-γ‖) := by
    rw [norm_sub_rev]
    exact (power_gap hB (h₂.bound z hz) (h₃.bound z hz) _).trans
      (mul_le_mul (hk (by positivity) hb j)
        ((hd z hz).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _) (b_pos _).le)
  have hM := b_pos (m*L)
  have hH := b_pos H
  have hm := b_pos m
  rw [stretch,stretch,signal,signal,← Finset.sum_sub_distrib,
    show b (H+2*m*(L+1))*‖β-γ‖ = b m * (b H * (b (m*L) * (b (m*L) * (b m * ‖β-γ‖)))) by
      rw [show H+2*m*(L+1) = m+H+m*L+m*L+m by ring];simp only [b_add,mul_assoc]]
  apply grid_sum hL (by positivity)
  intro i
  rw [← mul_sub,← mul_sub,norm_mul,norm_mul,norm_pow]
  exact mul_le_mul (hc i) (mul_le_mul (hk (norm_nonneg _) ((h₁.bound z hz).trans hp) i.1)
    (hw i.2) (norm_nonneg _) hM.le) (by positivity) hH.le

end
end ZilberPink.Schneider.ExpPeriod.Germ

/-! Extrapolation for auxiliary polynomials in an exponential and an elliptic function,
uniform in the grid, arithmetic approximant and order of vanishing. -/

namespace ZilberPink.Schneider.ExpPeriod.Germ

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

theorem extrapolation (D : Germ) {γ : ℂ} (hω : D.w*γ*turn ∈ D.L.lattice) :
    ∀ᶠ m : ℕ in atTop, ∀ (A J V S T L H : ℕ) (β : ℂ) (c : Grid L → ℤ),
      Room m A J V S T → m ≤ S → L*L ≤ 2^m →
      H + 100*m*(L+2*T+4) + 100*L*S^4 ≤ A →
      ‖β-γ‖ ≤ (b V)⁻¹ → (∀ i, ‖(c i:ℂ)‖ ≤ b H) →
      (∀ r < 2*T, coefficient (D.signal c β) r = 0) →
      ∀ r ≤ 2*T+1, ‖coefficient (D.signal c β) r‖ ≤ b A*(b V)⁻¹ + b A*(b A / b (S*T)) := by
  obtain ⟨s,hs,ht⟩ := D.periodic_grid hω
  obtain ⟨t,C,hp,hp',hC,h₁,h₂⟩ := D.line_disk_gap γ
  let ρ := min s t
  have hρ : 0 < ρ := lt_min hs hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp ht
  have he (a : ℝ) : ∀ᶠ m in atTop, a ≤ b m :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually (eventually_ge_atTop a)
  filter_upwards [eventually_ge_atTop n,he (2*C),he ρ⁻¹] with m hm hM hi A J V S T L H β c R hS hL hA hβ hc hz r hr
  let B := H+2*m*(L+1)+2*L*S^4
  have hcost : B + m*(2*T+1) ≤ A := by
    unfold B
    refine le_trans ?_ hA
    ring_nf
    omega
  have hF : b (H+m+2*L*S^4) ≤ b A := by
    apply b_mono
    refine le_trans ?_ hA
    ring_nf
    omega
  have hG : b (2*L*S^4) ≤ b B := b_mono (by unfold B;omega)
  obtain ⟨f,g,hf,hg,hh,hgerm⟩ := hn S (hm.trans hS) m L H c hL hc
  have hb := h₂ β (hβ.trans (inv_le_one_of_one_le₀ (b_one V)))
  have hd := D.signal_gap hC hM hL hc h₁ hb.1 (h₂ γ (by simp)).1 hb.2
  have hv := mul_le_mul (b_mono (show H+2*m*(L+1) ≤ B by unfold B;omega)) hβ (norm_nonneg _) (b_pos _).le
  have hz' (k : ℕ) (hk : k < 2*T) : coefficient (D.stretch c β) k = 0 := by
    rw [stretch_coeff,hz k hk,mul_zero]
  have hr' : ‖coefficient (D.signal c β) r‖ ≤ ‖coefficient (D.stretch c β) r‖ := by
    rw [stretch_coeff,norm_mul,norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ turn_norm)
  refine hr'.trans ?_
  exact cleared_jets (p:=D.stretch c γ) R hcost ((min_le_right _ _).trans hp') hi
    (disk_mono hf hf.pos le_rfl hF) (disk_mono hg hg.pos le_rfl hG)
    (fun z h => (hh z (h.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
    hgerm (D.analytic_stretch c γ) (D.analytic_stretch c β)
    (disk_mono hd hρ (min_le_right _ _) hv) hz' r hr

end
end ZilberPink.Schneider.ExpPeriod.Germ
