import ZilberPink.FiniteDiscriminant.Interpolation
import ZilberPink.FiniteDiscriminant.Jacobi
import ZilberPink.FiniteDiscriminant.Expansion

namespace ZilberPink.Schneider.Tate
open Filter RatioLog
noncomputable section

def samples (r m : ℕ) (q t : ℂ) :=
  ∑ i ∈ window m, tone i ((i:ℂ)^r*q^(index i)) t

def harmonics (r : ℕ) (τ t : ℂ) := theta r (E τ) (-Complex.exp t)

theorem cost_index (s : ℕ) (i : ℤ) : (s:ℤ)*|i|-(s+1)^2 ≤ index i := by
  have h := twice_index i
  rcases le_total 0 i with h₁|h₁
  · rw [abs_of_nonneg h₁]
    nlinarith only [h,h₁,sq_nonneg (i-((s:ℤ)+1))]
  rw [abs_of_nonpos h₁]
  nlinarith only [h,h₁,sq_nonneg (i+((s:ℤ)+1))]

theorem sampling_band {d : Disk} {q : ℂ} (h : d.At 1 q) (s m r : ℕ) :
    Band d s (((s:ℤ)+1)^2) (samples r m q) := by
  refine Band.sum fun i _ => .term _ ((((d.at_int i).pow r).mul (h.pow (index i))).mono ?_)
  simpa only [zero_mul,one_mul,zero_add] using cost_index s i

theorem sampled_jet (r m n : ℕ) (q : ℂ) :
    iteratedDeriv n (samples r m q) 0 = trunc (r+n) m q (-1) := by
  unfold samples trunc
  have ha (i : ℤ) : AnalyticAt ℂ (tone i ((i:ℂ)^r*q^(index i))) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  rw [iteratedDeriv_fun_sum (fun i _ => (ha i).contDiffAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tone_jet,term,neg_neg,one_zpow,mul_one,pow_add]
  ring

theorem harmonics_analytic {τ : ℂ} (h : 0 < τ.im) (r : ℕ) (z : ℂ) :
    AnalyticAt ℂ (harmonics r τ) z :=
  (show Differentiable ℂ (harmonics r τ) from fun t => (theta_deriv h r t).differentiableAt).analyticAt _

theorem harmonic_jet {τ : ℂ} (h : 0 < τ.im) (r n : ℕ) :
    iteratedDeriv n (harmonics r τ) 0 = theta (r+n) (E τ) (-1) := by
  induction n generalizing r with
  | zero => simp [harmonics]
  | succ n ih =>
    have he : deriv (harmonics r τ) = harmonics (r+1) τ :=
      funext fun t => (theta_deriv h r t).deriv
    rw [iteratedDeriv_succ',he,ih, show r+1+n = r+(n+1) by omega]

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

noncomputable section

def num (τ z : ℂ) := top (theta 1 (E τ) 1) (theta 2 (E τ) 1) (theta 3 (E τ) 1)
  (harmonics 0 τ z) (harmonics 1 τ z) (harmonics 2 τ z)

def den (τ z : ℂ) := bottom (theta 1 (E τ) 1) (harmonics 0 τ z)

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

noncomputable section

def sampleN (m : ℕ) (q z : ℂ) :=
  top (trunc 1 m q 1) (trunc 2 m q 1) (trunc 3 m q 1)
    (samples 0 m q z) (samples 1 m q z) (samples 2 m q z)
def sampleB (m : ℕ) (q z : ℂ) := bottom (trunc 1 m q 1) (samples 0 m q z)

variable {d : Disk} {s : ℕ} {C : ℤ} {f g : ℂ → ℂ}

theorem Band.sub (h : Band d s C f) (h' : Band d s C g) : Band d s C (fun z => f z - g z) := by
  rw [show (fun z => f z - g z) = f + (fun z => -1*g z) by funext z;simp [sub_eq_add_neg]]
  exact h.add (h'.scale (d.V.toSubring.neg_mem d.V.one_mem))

theorem sampling_int {q : ℂ} (h : d.At 1 q) (m r : ℕ) :
    Band d 0 0 (samples r m q) := by
  refine Band.sum fun i _ => .term _ ((((d.at_int i).pow r).mul (h.pow (index i))).mono ?_)
  simp

theorem sample_band {q : ℂ} {m : ℕ} (ht : ∀ r, trunc r m q 1 ∈ d.V)
    (hr : ∀ r, Band d s C (samples r m q)) :
    Band d s (2*C) (sampleN m q) ∧ Band d s (2*C) (sampleB m q) := by
  let V := d.V.toSubring
  have hu : 12*(trunc 1 m q 1)^2 ∈ d.V := V.mul_mem (natCast_mem V 12) (V.pow_mem (ht _) _)
  have hv : 4*trunc 1 m q 1*trunc 3 m q 1-3*(trunc 2 m q 1)^2 ∈ d.V :=
    V.sub_mem (V.mul_mem (V.mul_mem (natCast_mem V 4) (ht _)) (ht _))
      (V.mul_mem (natCast_mem V 3) (V.pow_mem (ht _) _))
  have hw (r : ℕ) : Band d s (2*C) (fun z => samples r m q z ^ 2) := by
    rw [mul_comm 2 C]
    exact (hr r).pow 2
  have hz : Band d s (2*C) (fun z => samples 2 m q z * samples 0 m q z) := by
    rw [two_mul]
    exact (hr 2).mul (hr 0)
  exact ⟨(((hw 1).sub hz).scale hu).add ((hw 0).scale hv),(hw 0).scale hu⟩

end
end ZilberPink.Schneider.Tate

/-!
# Bounding the denominator at the half-period

The constant theta moment at −1 is twice a unit, even over
the prime two. Pairing indices explicitly avoids treating
division by two as an integral operation.
-/

namespace ZilberPink.Schneider.Tate

noncomputable section

variable {d : Disk} {q : ℂ}

private theorem invertible {x : ℂ} (h : d.At 1 (x-1)) : x ≠ 0 ∧ x⁻¹ ∈ d.V := by
  rw [Disk.At,zpow_one] at h
  have ht : d.t*x ∉ d.V := by
    intro hh
    apply d.pole
    rw [show d.t = d.t*x - d.t*(x-1) by ring]
    exact d.V.toSubring.sub_mem hh h
  have hx : x ≠ 0 := by intro he;apply ht;simp [he]
  refine ⟨hx,?_⟩
  rw [show x⁻¹ = 1 - (d.t*x)⁻¹*(d.t*(x-1)) by field_simp [d.ne];ring]
  exact d.V.toSubring.sub_mem d.V.one_mem (d.V.toSubring.mul_mem ((d.V.mem_or_inv_mem _).resolve_left ht) h)

private theorem trunc_step (r m : ℕ) (q Z : ℂ) :
    trunc r (m+1) q Z = term r q Z (-((m:ℤ)+1)) + term r q Z (m+2) + trunc r m q Z := by
  have he : window (m+1) = insert (-((m:ℤ)+1)) (insert ((m:ℤ)+2) (window m)) := by
    ext i
    simp only [window,Finset.mem_insert,Finset.mem_Icc,Nat.cast_add,Nat.cast_one]
    omega
  have h₁ : -((m:ℤ)+1) ∉ insert ((m:ℤ)+2) (window m) := by simp only [window,Finset.mem_insert,Finset.mem_Icc];omega
  have h₂ : (m:ℤ)+2 ∉ window m := by simp only [window,Finset.mem_Icc];omega
  rw [trunc,he,Finset.sum_insert h₁,Finset.sum_insert h₂,add_assoc,trunc]

private theorem increments (hq : d.At 1 q) (m : ℕ) :
    d.At 1 (trunc 1 m q 1 + 1) ∧ d.At 1 (trunc 0 m q (-1)/2-1) := by
  induction m with
  | zero =>
    have h : window 0 = {0,1} := by ext i;simp only [window,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton];omega
    simp [trunc,h,term,index,d.at_zero]
  | succ m ih =>
    let i := -((m:ℤ)+1)
    let j := (m:ℤ)+2
    have he : index i = index j := by unfold index i j;congr 2;ring
    have hpos : 0 < index j := by
      have h := twice_index j
      have hj : 2 ≤ j := by unfold j;omega
      exact_mod_cast (show (0:ℤ) < index j by nlinarith only [hj,h])
    have hp : d.At 1 (q^index j) := (hq.pow _).mono (by omega)
    have hterm (n : ℤ) (hn : index n = index j) : d.At 1 (term 1 q 1 n) := by
      have h : (-1:ℂ)^n ∈ d.V := by
        rw [neg_one_zpow_eq_ite]
        split_ifs
        · exact d.V.one_mem
        exact d.V.toSubring.neg_mem d.V.one_mem
      rw [term,pow_one,hn,mul_right_comm]
      exact hp.scale (d.V.toSubring.mul_mem (intCast_mem d.V.toSubring n) h)
    have hs : term 0 q (-1) i + term 0 q (-1) j = 2*q^index j := by
      simp only [term,pow_zero,neg_neg,one_zpow,mul_one,one_mul,he,two_mul]
    rw [trunc_step,trunc_step]
    constructor
    · rw [add_assoc]
      exact ((hterm i he).add (hterm j rfl)).add ih.1
    rw [hs,show (2*q^index j+trunc 0 m q (-1))/2-1 = q^index j+(trunc 0 m q (-1)/2-1) by ring]
    exact hp.add ih.2

theorem bottom_unit (hq : d.At 1 q) (m : ℕ) :
    let B := bottom (trunc 1 m q 1) (samples 0 m q 0)
    B ≠ 0 ∧ (48:ℂ)/B ∈ d.V := by
  let a := -trunc 1 m q 1
  let x := trunc 0 m q (-1)/2
  obtain ⟨ha,hx⟩ := increments hq m
  have h : d.At 1 (a-1) := by rw [show a-1 = -(trunc 1 m q 1+1) by unfold a;ring];exact ha.neg
  obtain ⟨ha,ha'⟩ := invertible h
  obtain ⟨hx,hx'⟩ := invertible (x:=x) hx
  have he : samples 0 m q 0 = trunc 0 m q (-1) := by simpa using sampled_jet 0 m 0 q
  have hB : bottom (trunc 1 m q 1) (samples 0 m q 0) = 48*(a*x)^2 := by
    rw [he,bottom]
    unfold a x
    ring
  rw [hB]
  refine ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero ha hx)),?_⟩
  rw [show (48:ℂ)/(48*(a*x)^2) = (a⁻¹*x⁻¹)^2 by field_simp]
  exact d.V.toSubring.pow_mem (d.V.toSubring.mul_mem ha' hx') _

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Legendre Legendre.CM DiscPart Filter Polynomial
open scoped Topology
noncomputable section

theorem q_eq_E (z : ℂ) : Node.q z = E z := by
  rw [Node.q_eq,Function.Periodic.qParam,E,RatioLog.turn]
  simp

variable {d : Disk} {n : ℕ}

theorem Models.nome (d : Disk) (n : ℕ) : ∃ q, d.At 1 q ∧ Models d n E q := by
  obtain ⟨P,hP,h₀,h⟩ := approximate_nome n
  have hi (i : ℕ) := integral_mem d.V (hP i)
  rw [show Node.q=E from funext q_eq_E] at h
  refine ⟨_,?_,P,hi,h,rfl⟩
  have hv := congrArg (eval d.t⁻¹) (X_mul_divX_add P)
  simp only [eval_add,eval_mul,eval_C,eval_X,coeff_zero_eq_eval_zero,h₀,add_zero] at hv
  rw [←hv,Disk.At,zpow_one,mul_inv_cancel_left₀ d.ne]
  exact eval_local d fun j => by rw [coeff_divX]; apply hi

theorem Models.part (k : ℕ) : Models d n (fun z => DiscPart.part k (Delta.J z)) (DiscPart.part k d.t) := by
  induction k with
  | zero => simpa [DiscPart.part,poly] using (one (d:=d) (n:=n))
  | succ k ih =>
    rw [part_succ _ d.ne,div_eq_mul_inv,←inv_pow]
    have h := ih.add ((constant (integral_mem d.V (advance_mem k))).mul (param.pow (k+1)))
    refine h.congr ?_
    filter_upwards [eventually_regular] with z hz
    rw [part_succ _ hz,localParam,div_eq_mul_inv,inv_pow]

theorem Models.disc : Models d n Node.disc (DiscPart.part n d.t/d.t) := by
  rw [div_eq_mul_inv]
  refine ((part n).mul param).near ?_
  have h := (remainder_term n).limit.mul param_limit
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_regular,cusp_pos] with z hz hp
  have he : Node.disc z = Delta.disc z := by
    rw [Node.disc,Node.lift,UpperHalfPlane.ofComplex_apply_of_im_pos hp]
    rfl
  simp only [localParam,DiscPart.part,he,cleared,pow_zero,one_mul,DiscPart.remainder]
  field_simp [hz]
  ring

theorem near_theta (n r : ℕ) {Z : ℂ} (hZ : ‖Z‖ = 1) :
    Near n (fun τ => theta r (E τ) Z) (fun τ => trunc r (n+1) (E τ) Z) := by
  obtain ⟨C,hC⟩ := theta_tail r (n+1)
  have he : Tendsto E cusp (𝓝 0) := (funext q_eq_E) ▸ Node.q_limit
  have hv := unit_limit.norm.pow n
  have h := ((tendsto_const_nhds (x:=C)).mul hv).mul he.norm
  rw [norm_zero,mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [he.eventually hC] with z hz
  rw [norm_mul,norm_pow,norm_mul,q_eq_E,mul_pow,
    show C*(‖Delta.J z‖^n*‖E z‖^n)*‖E z‖ = ‖Delta.J z‖^n*(C*‖E z‖^(n+1)) by ring]
  exact mul_le_mul_of_nonneg_left (hz Z hZ) (by positivity)

theorem Models.theta {q Z : ℂ} (h : Models d n E q) (r : ℕ) (hZ : Z = 1 ∨ Z = -1) :
    Models d n (fun τ => Tate.theta r (E τ) Z) (trunc r (n+1) q Z) := by
  have hv : ‖Z‖ = 1 := by rcases hZ with h|h <;> simp [h]
  have hu (j : ℤ) : (-Z)^j ∈ d.V := by
    rcases hZ with he|he
    · rw [he]
      have h₁ : (-1:ℂ) ∈ d.V := d.V.toSubring.neg_mem d.V.one_mem
      cases j with
      | ofNat n => exact d.V.toSubring.pow_mem h₁ n
      | negSucc n =>
        rw [zpow_negSucc, ←inv_pow,inv_neg,inv_one]
        exact d.V.toSubring.pow_mem h₁ _
    rw [he,neg_neg,one_zpow]
    exact d.V.one_mem
  refine Models.near ?_ (near_theta n r hv)
  exact Models.sum fun j _ => (((Models.int j).pow r).mul (h.pow (index j))).mul (Models.constant (hu j))

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Legendre Legendre.CM Filter RatioLog
open scoped Topology
noncomputable section

structure Tracks (d : Disk) (n : ℕ) (F : ℂ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  real : ∀ᶠ z in cusp, AnalyticAt ℂ (F z) 0
  sampled : AnalyticAt ℂ f 0
  coeff : ∀ r, Models d n (fun z => iteratedDeriv r (F z) 0) (iteratedDeriv r f 0)

variable {d : Disk} {n : ℕ}

namespace Tracks

variable {F G : ℂ → ℂ → ℂ} {f g : ℂ → ℂ}

theorem value (h : Tracks d n F f) : Models d n (fun z => F z 0) (f 0) := by
  simpa using h.coeff 0

theorem constant {a : ℂ} (h : Models d n f a) : Tracks d n (fun z _ => f z) (fun _ => a) := by
  refine ⟨.of_forall fun _ => analyticAt_const,analyticAt_const,?_⟩
  rintro (_|i)
  · simpa using h
  simpa [iteratedDeriv_const] using (Models.zero (n:=n) (d:=d))

theorem nat (j : ℕ) : Tracks d n (fun _ _ => (j:ℂ)) (fun _ => (j:ℂ)) :=
  constant (Models.nat j)

theorem exp : Tracks d n (fun _ => Complex.exp) Complex.exp := by
  refine ⟨.of_forall fun _ => analyticAt_cexp,analyticAt_cexp,fun r => ?_⟩
  simp only [iteratedDeriv_eq_iterate,Complex.iter_deriv_exp,Complex.exp_zero]
  exact Models.one

theorem add (h : Tracks d n F f) (k : Tracks d n G g) :
    Tracks d n (fun z t => F z t+G z t) (fun t => f t+g t) := by
  refine ⟨(h.real.and k.real).mono (fun _ ha => ha.1.add ha.2),h.sampled.add k.sampled,fun r => ?_⟩
  rw [iteratedDeriv_fun_add h.sampled.contDiffAt k.sampled.contDiffAt]
  refine ((h.coeff r).add (k.coeff r)).congr ?_
  filter_upwards [h.real,k.real] with z hf hg
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt]

theorem sub (h : Tracks d n F f) (k : Tracks d n G g) :
    Tracks d n (fun z t => F z t-G z t) (fun t => f t-g t) := by
  refine ⟨(h.real.and k.real).mono (fun _ ha => ha.1.sub ha.2),h.sampled.sub k.sampled,fun r => ?_⟩
  rw [iteratedDeriv_fun_sub h.sampled.contDiffAt k.sampled.contDiffAt]
  refine ((h.coeff r).sub (k.coeff r)).congr ?_
  filter_upwards [h.real,k.real] with z hf hg
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt]

theorem mul (h : Tracks d n F f) (k : Tracks d n G g) :
    Tracks d n (fun z t => F z t*G z t) (fun t => f t*g t) := by
  refine ⟨(h.real.and k.real).mono (fun _ ha => ha.1.mul ha.2),h.sampled.mul k.sampled,fun r => ?_⟩
  rw [iteratedDeriv_fun_mul h.sampled.contDiffAt k.sampled.contDiffAt]
  refine (Models.sum (T:=Finset.range (r+1)) fun j _ => ((Models.nat (r.choose j)).mul (h.coeff j)).mul (k.coeff (r-j))).congr ?_
  filter_upwards [h.real,k.real] with z hf hg
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]

theorem pow (h : Tracks d n F f) (j : ℕ) : Tracks d n (fun z t => F z t^j) (fun t => f t^j) := by
  induction j with
  | zero => simp only [pow_zero]; exact constant Models.one
  | succ j ih => simp only [pow_succ]; exact ih.mul h

theorem theta {q : ℂ} (h : Models d n E q) (hq : d.At 1 q) (r : ℕ) :
    Tracks d n (harmonics r) (samples r (n+1) q) := by
  refine ⟨cusp_pos.mono fun _ hz => harmonics_analytic hz r 0, (sampling_band hq 0 (n+1) r).analytic 0,fun k => ?_⟩
  rw [sampled_jet]
  refine (h.theta (r+k) (.inr rfl)).congr ?_
  exact cusp_pos.mono fun _ hz => (harmonic_jet hz r k).symm

theorem termFn (h : Tracks d n F f) (k : Tracks d n G g) {L : ℕ} (i : Grid L) :
    Tracks d n (fun z => Tate.termFn (F z) (G z) i) (Tate.termFn f g i) :=
  ((exp.pow _).mul (h.pow _)).mul (k.pow _)

theorem accel (h : Tracks d n F f) (k : Tracks d n G g) :
    Models d n (fun z => Tate.accel (F z) (G z)) (Tate.accel f g) :=
  (((h.coeff 2).mul k.value).sub (h.value.mul (k.coeff 2))).sub ((Models.nat 6).mul (h.value.pow 2))

end Tracks

namespace Models
open ExpPeriod
variable {F G H : ℂ → ℂ} {a b c : ℂ}

private theorem flow (h : Models d n F a) (k : Models d n G b) (l : Models d n H c) (r i j m : ℕ) :
    Models d n (fun z => ExpPeriod.flow (F z) (G z) 1 1 (F z) (H z) 0 r i j m)
      (ExpPeriod.flow a b 1 1 a c 0 r i j m) := by
  induction r generalizing i j m with
  | zero => exact (h.pow i).mul ((l.pow j).mul (zero.pow m))
  | succ r ih =>
    exact (((h.mul one).mul (nat i)).mul (ih i j m)).add
      (one.mul ((((nat j).mul h).mul (ih i (j-1) (m+1))).add
        ((nat m).mul (((nat 6).mul (ih i (j+2) (m-1))).add (k.mul (ih i j (m-1)))))))

end Models

theorem Tracks.convolution {F G : ℂ → ℂ → ℂ} {f g : ℂ → ℂ} (h : Tracks d n F f) (k : Tracks d n G g)
    {L : ℕ} (i : Grid L) (r : ℕ) :
    Models d n (fun z => Tate.convolution (F z) (G z) (Tate.accel (F z) (G z)) i r)
      (Tate.convolution f g (Tate.accel f g) i r) := by
  refine Models.sum fun v _ => ?_
  exact ((((Models.nat (r.choose v)).mul ((k.pow L).coeff (r-v))).mul (k.value.pow (r-v))).mul
    ((k.value.pow _).mul (k.value.flow (h.accel k) h.value v _ _ 0)))

end
end ZilberPink.Schneider.Tate
