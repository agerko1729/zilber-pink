import ZilberPink.Elliptic.CoefficientSize

/-!
# Two elliptic coordinates and an exponential on a plane

In the geometric time used here, the first lattice period is one.
The arithmetic speeds of the exponential are D.w times α and β.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Curve
noncomputable section

variable (D : Curve) {L : ℕ}

def ray (c : Table L) (u α β s t : ℂ) : ℂ :=
  planeValue c (D.xFn (u+t)) (D.xFn (u+s*t)) (Complex.exp ((α+β*s)*t))

end
end ZilberPink.Schneider.ExpPeriod.Vector

/-!
# Slope polynomials for two elliptic coordinates and an exponential

The first two factors use the elliptic jet recurrence. The last
uses the Taylor coefficients of the exponential of a linear form.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector
open Polynomial Curve
open Curve.RayInput (conv conv_degree)
noncomputable section
variable {K : Type} [Field K] {σ : K →+* ℂ} {D : Curve} {u α β : ℂ}

private theorem scaled_eq (w : ℂ) (f : ℂ → ℂ) (r : ℕ) :
    FrameTaylor.scaled w f r = w^r * CauchyJet.coefficient f r := by
  simp only [FrameTaylor.scaled,OrbitDescent.Jet.coeff,CauchyJet.coefficient,smul_eq_mul,div_eq_mul_inv,mul_comm]

def expTerm (p : K[X]) (k r : ℕ) := C ((k:K)^r/(r.factorial:K))*p^r

theorem expTerm_degree {p : K[X]} (hp : p.natDegree ≤ 1) (k r : ℕ) :
    (expTerm p k r).natDegree ≤ r := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  simpa only [mul_one] using Nat.mul_le_mul_left r hp

private theorem analytic_exp (t : ℂ) (k : ℕ) :
    AnalyticAt ℂ (fun z => Complex.exp (t*z)^k) 0 :=
  (analyticAt_const.mul analyticAt_id).cexp.pow k

private theorem expTerm_eval {p : K[X]} {s w t : ℂ} (hp : p.eval₂ σ s = w*t) (k r : ℕ) :
    (expTerm p k r).eval₂ σ s = FrameTaylor.scaled w (fun z => Complex.exp (t*z)^k) r := by
  have he : (fun z => Complex.exp (t*z)^k) = fun z => Complex.exp (((k:ℂ)*t)*z) := by
    ext z;rw [mul_assoc,Complex.exp_nat_mul]
  rw [expTerm,eval₂_mul,eval₂_C,eval₂_pow,hp,map_div₀,map_pow,map_natCast,map_natCast,he,scaled_eq,
    CauchyJet.coefficient,smul_eq_mul,iteratedDeriv_cexp_const_mul]
  simp only [mul_zero,Complex.exp_zero,mul_one,mul_pow,div_eq_mul_inv]
  ring

structure Input (K : Type) where
  left : JetInput K
  a : K
  b : K

namespace Input

structure Realizes (T : Input K) (σ : K →+* ℂ) (D : Curve) (u α β : ℂ) : Prop where
  left : T.left.Realizes σ D u
  a_eq : σ T.a = D.w * α
  b_eq : σ T.b = D.w * β

def speed (T : Input K) := C T.a + C T.b * X

/-- Contribution of a trivariate monomial to the coefficient of order r. -/
def basis (T : Input K) (i j k r : ℕ) :=
  conv (conv (T.left.term 1 i) (T.left.term X j)) (expTerm T.speed k) r

def poly (T : Input K) {L : ℕ} (c : Table L) (r : ℕ) :=
  ∑ i, ∑ j, ∑ k, C (c i j k:K) * T.basis i.val j.val k.val r

theorem speed_degree (T : Input K) : T.speed.natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem basis_degree (T : Input K) (i j k r : ℕ) : (T.basis i j k r).natDegree ≤ r :=
  conv_degree (conv_degree (T.left.term_degree (by simp) i) (T.left.term_degree (by simp) j))
    (expTerm_degree T.speed_degree k) r

theorem poly_degree (T : Input K) {L : ℕ} (c : Table L) (r : ℕ) :
    (T.poly c r).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (T.basis_degree ..)

private theorem conv_eval {w s : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {p q : ℕ → K[X]} (hp : ∀ r, (p r).eval₂ σ s = FrameTaylor.scaled w f r)
    (hq : ∀ r, (q r).eval₂ σ s = FrameTaylor.scaled w g r) (r : ℕ) :
    (conv p q r).eval₂ σ s = FrameTaylor.scaled w (fun t => f t * g t) r := by
  rw [conv,eval₂_finsetSum,FrameTaylor.scaled_mul w hf hg]
  exact Finset.sum_congr rfl fun m _ => by rw [eval₂_mul,hp,hq]

private theorem analytic_monomial (hu : u ∉ D.L.lattice) (t : ℂ) (i : ℕ) :
    AnalyticAt ℂ (fun z => D.xFn (u+t*z)^i) 0 :=
  (D.line_analytic (u:=u) (β:=t) (z:=0) (by simpa using hu)).pow i

variable {T : Input K} (h : T.Realizes σ D u α β)
    (hu : u ∉ D.L.lattice)

include h hu in
theorem Realizes.basis_eval (s : ℂ) (i j k r : ℕ) :
    (T.basis i j k r).eval₂ σ s = FrameTaylor.scaled D.w
      (fun t => D.xFn (u+t)^i * D.xFn (u+s*t)^j * Complex.exp ((α+β*s)*t)^k) r := by
  have h₁ : (1:K[X]).eval₂ σ s = D.w * 1 / D.w := by simp [D.hw]
  have h₂ : (X:K[X]).eval₂ σ s = D.w * s / D.w := by rw [eval₂_X,mul_div_cancel_left₀ _ D.hw]
  have h₃ : T.speed.eval₂ σ s = D.w * (α+β*s) := by
    rw [speed,eval₂_add,eval₂_mul,eval₂_C,eval₂_C,eval₂_X,h.a_eq,h.b_eq]
    ring
  have hf := analytic_monomial hu 1 i
  have hg := analytic_monomial hu s j
  have hk := analytic_exp (α+β*s) k
  have hl := conv_eval hf hg (h.left.term_eval hu h₁ i) (h.left.term_eval hu h₂ j)
  have he := conv_eval (hf.fun_mul hg) hk hl (expTerm_eval h₃ k) r
  simpa only [one_mul,basis] using he

private theorem scaled_sum {ι : Type} [Fintype ι] (w : ℂ) (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (r : ℕ) :
    FrameTaylor.scaled w (fun t => ∑ i, f i t) r = ∑ i, FrameTaylor.scaled w (f i) r := by
  unfold FrameTaylor.scaled
  rw [FrameTaylor.coeff_sum _ _ (fun i _ => hf i),Finset.mul_sum]

include h hu in
/-- Evaluation at arbitrary slopes includes constant second or third coordinates. -/
theorem Realizes.poly_eval {L : ℕ} (c : Table L) (s : ℂ) (r : ℕ) :
    (T.poly c r).eval₂ σ s = D.w^r * CauchyJet.coefficient (ray D c u α β s) r := by
  let f := fun (i j k : Fin (L+1)) t =>
    D.xFn (u+t)^i.val * D.xFn (u+s*t)^j.val * Complex.exp ((α+β*s)*t)^k.val
  let g := fun i j k t => (c i j k:ℂ) * f i j k t
  have ha (i j k : Fin (L+1)) : AnalyticAt ℂ (g i j k) 0 := by
    have hi := analytic_monomial hu 1 i.val
    simp only [one_mul] at hi
    exact analyticAt_const.mul ((hi.mul (analytic_monomial hu s j.val)).mul
      (analytic_exp (α+β*s) k.val))
  have hb (i j : Fin (L+1)) : AnalyticAt ℂ (fun t => ∑ k, g i j k t) 0 :=
    Finset.analyticAt_fun_sum _ fun k _ => ha i j k
  have hc (i : Fin (L+1)) : AnalyticAt ℂ (fun t => ∑ j, ∑ k, g i j k t) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => hb i j
  have he : ray D c u α β s = fun t => ∑ i, ∑ j, ∑ k, g i j k t := by
    funext t
    simp only [ray,planeValue,g,f,mul_assoc]
  rw [←scaled_eq,he,poly,eval₂_finsetSum,scaled_sum _ _ hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_finsetSum,scaled_sum _ _ (hb i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_finsetSum,scaled_sum _ _ (ha i j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_mul,eval₂_C,map_intCast,h.basis_eval hu]
  exact (FrameTaylor.scaled_const_mul D.w _ (f i j k) r).symm

end Input
end
end ZilberPink.Schneider.ExpPeriod.Vector

/-!
# Clearing the slope coefficients

Use the same denominator for the exponential as for each elliptic
coordinate. The factorial and the power of the speed denominator
divide this denominator at every order in the jet.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector
open Curve RatioLog Polynomial
open Curve.RayInput (conv denominator_pos jetBudget)
noncomputable section
variable {K : Type} [Field K]
namespace Input

structure Cleared (T : Input K) (a m : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ 2^m
  left : T.left.Cleared a m
  speed₁ : Sized ((a:K) * T.a) m
  speed₂ : Sized ((a:K) * T.b) m

variable {a m L H b d : ℕ}

private theorem sized_sum {I : Type} (s : Finset I) (f : I → K)
    (hf : ∀ i ∈ s, Sized (f i) b) (hc : s.card ≤ 2^m) :
    Sized (∑ i ∈ s, f i) (m+b) := by
  classical
  rw [←Finset.sum_attach]
  exact Sized.sum (fun i : s => hf i.val i.property) (by simpa using hc)

private def Bounded (H b : ℕ) (p : K[X]) := ∀ n ≤ H, Sized (p.coeff n) b

private theorem Bounded.linear {x y : K} (hx : Sized x m) (hy : Sized y m) :
    Bounded H m (C x + C y * X) := by
  intro n _
  rcases n with _ | _ | n
  · simpa using hx
  · simpa using hy
  simpa [coeff_C,coeff_X] using Sized.nat (K:=K) (Nat.zero_le (2^m))

private theorem Bounded.mul {p q : K[X]} (hf : Bounded H b p) (hg : Bounded H d q)
    (hH : H+1 ≤ 2^m) : Bounded H (m+(b+d)) (p*q) := by
  intro n hn
  rw [coeff_mul]
  refine sized_sum _ _ ?_ (by rw [Finset.Nat.card_antidiagonal]; omega)
  intro i hi
  have he := Finset.mem_antidiagonal.mp hi
  exact (hf _ (by omega)).mul (hg _ (by omega))

private theorem Bounded.pow {p : K[X]} (hf : Bounded H b p) (hH : H+1 ≤ 2^m) (r : ℕ) :
    Bounded H ((m+b)*r) (p^r) := by
  induction r with
  | zero =>
    have h₀ : Sized (0:K) 0 := by simpa using Sized.nat (K:=K) (show 0 ≤ 2^0 by decide)
    have h₁ : Sized (1:K) 0 := by simpa using Sized.nat (K:=K) (show 1 ≤ 2^0 by decide)
    simpa using Bounded.linear (H:=H) h₁ h₀
  | succ r ih =>
    rw [pow_succ',show (m+b)*(r+1) = m+(b+(m+b)*r) by ring]
    exact hf.mul ih hH

private theorem conv_bound {p q : ℕ → K[X]} {x y : K}
    (hp : ∀ r ≤ H, Bounded H b (C x * p r)) (hq : ∀ r ≤ H, Bounded H d (C y * q r))
    (hH : H+1 ≤ 2^m) (r : ℕ) (hr : r ≤ H) :
    Bounded H (m+(m+(b+d))) (C (x*y) * conv p q r) := by
  intro n hn
  rw [conv,Finset.mul_sum,finsetSum_coeff]
  refine sized_sum _ _ ?_ (by rw [Finset.card_range]; omega)
  intro k hk
  rw [Finset.mem_range] at hk
  rw [map_mul,mul_mul_mul_comm]
  exact ((hp k (by omega)).mul (hq (r-k) (by omega)) hH) n hn

private theorem denominator_bound (ha : a ≤ 2^m) (hn : L+2*H+6 ≤ 2^m) :
    RayInput.denominator a L H ≤ 2^(m*H+m*(L+2*H)) := by
  rw [RayInput.denominator,pow_add 2,pow_mul,pow_mul]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow H).trans (Nat.pow_le_pow_left (by omega) H))
    (Nat.pow_le_pow_left ha _)

variable [CharZero K] {σ : K →+* ℂ} {D : Curve} {u α β : ℂ}

private def expense (L H m : ℕ) := 10*(L+H+1)*(m+1)

private theorem term_bound {U : JetInput K} (hu : U.Realizes σ D u) (hz : u ∉ D.L.lattice)
    (ha : 0 < a) (hm : a ≤ 2^m) (hU : U.Cleared a m) (hn : L+2*H+6 ≤ 2^m)
    {p : K[X]} (hp : Bounded H m (C (a:K) * p)) {i r : ℕ} (hi : i ≤ L) (hr : r ≤ H) :
    Bounded H (expense L H m) (C (RayInput.denominator a L H:K) * U.term p i r) := by
  let N := L+2*H
  have ht : i+2*r ≤ N := by unfold N; omega
  let z := jetNumerator (a:K) ((a:K)^2*U.h) ((a:K)*U.x) ((a:K)*U.y) i r
  have hb : Sized z (m*N+(3*m+3)*r) :=
    jetNumerator_bound (Sized.nat hm) hU.h hU.x hU.y hn ht
  have hd : r.factorial * a^(i+2*r) ∣ RayInput.denominator a L H :=
    mul_dvd_mul (Nat.factorial_dvd_factorial hr) (pow_dvd_pow a ht)
  obtain ⟨b,hb'⟩ := hd
  have hh : b ≤ RayInput.denominator a L H :=
    Nat.le_of_dvd (denominator_pos ha L H) ⟨_,hb'.trans (mul_comm ..)⟩
  have hg : Sized (b:K) (m*H+m*N) := Sized.nat (hh.trans (denominator_bound hm hn))
  have he : (RayInput.denominator a L H:K) * U.entry i r = ((b:K)*z) * (a:K)^r := by
    have h := hu.entry_scaled hz (Nat.cast_ne_zero.mpr ha.ne' : (a:K) ≠ 0) i r
    rw [hb',Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,show i+2*r = (i+r)+r by omega,pow_add]
    unfold z
    rw [←h]
    ring
  have hP : C (RayInput.denominator a L H:K) * U.term p i r = C ((b:K)*z) * (C (a:K) * p)^r := by
    rw [JetInput.term,←mul_assoc,←map_mul,he,map_mul,map_pow,mul_pow,mul_assoc]
  intro k hk
  rw [hP,coeff_C_mul]
  have hH : H+1 ≤ 2^m := by omega
  refine ((hg.mul hb).mul ((hp.pow hH r) k hk)).mono ?_
  have h := Nat.mul_le_mul_left (5*m+3) hr
  unfold expense N
  ring_nf at h ⊢
  omega

private theorem exp_bound (ha : 0 < a) (hm : a ≤ 2^m) (hn : L+2*H+6 ≤ 2^m)
    {p : K[X]} (hp : Bounded H m (C (a:K)*p)) {i r : ℕ} (hi : i ≤ L) (hr : r ≤ H) :
    Bounded H (expense L H m) (C (RayInput.denominator a L H:K)*expTerm p i r) := by
  have hd : r.factorial*a^r ∣ RayInput.denominator a L H :=
    mul_dvd_mul (Nat.factorial_dvd_factorial hr) (pow_dvd_pow a (by omega))
  obtain ⟨q,hq⟩ := hd
  have hh : q ≤ RayInput.denominator a L H :=
    Nat.le_of_dvd (denominator_pos ha L H) ⟨_,hq.trans (mul_comm ..)⟩
  have ht := Sized.nat (K:=K) (hh.trans (denominator_bound hm hn))
  have hs := Sized.nat (K:=K) (show i ≤ 2^m by omega)
  have he : C (RayInput.denominator a L H:K)*expTerm p i r = C ((q:K)*(i:K)^r)*(C (a:K)*p)^r := by
    rw [expTerm,←mul_assoc,←map_mul,mul_pow,←map_pow,←mul_assoc,←map_mul]
    congr 2
    rw [hq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    have hfact : (r.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  intro k hk
  rw [he,coeff_C_mul]
  have hH : H+1 ≤ 2^m := by omega
  refine ((ht.mul (hs.pow r)).mul ((hp.pow hH r) k hk)).mono ?_
  have h := Nat.mul_le_mul_left m hr
  unfold expense
  ring_nf at h ⊢
  omega

variable {T : Input K} (h : T.Realizes σ D u α β)
    (hu : u ∉ D.L.lattice) (hT : T.Cleared a m) (hn : L+2*H+6 ≤ 2^m)

include h hu hT hn in
/-- One denominator and one bound for every table entry and slope coefficient. -/
theorem Realizes.basis_bound {i j k r : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L) (hr : r ≤ H) (n : ℕ) :
    Sized (((RayInput.denominator a L H ^ 3:ℕ):K) * (T.basis i j k r).coeff n) (jetBudget L H m) := by
  by_cases he : n ≤ H
  swap
  · rw [coeff_eq_zero_of_natDegree_lt ((T.basis_degree ..).trans_lt (by omega)),mul_zero]
    simpa using Sized.nat (K:=K) (Nat.zero_le (2^(jetBudget L H m)))
  have h₀ : Sized (0:K) m := by simpa using Sized.nat (K:=K) (Nat.zero_le (2^m))
  have ha := Sized.nat (K:=K) hT.small
  have h₁ : Bounded H m (C (a:K) * 1) := by simpa using Bounded.linear (H:=H) ha h₀
  have h₂ : Bounded H m (C (a:K) * X) := by simpa using Bounded.linear (H:=H) h₀ ha
  have h₃ : Bounded H m (C (a:K) * T.speed) := by
    rw [speed,mul_add,←mul_assoc,←map_mul,←map_mul]
    exact Bounded.linear hT.speed₁ hT.speed₂
  have hf (t : ℕ) (ht : t ≤ H) := term_bound h.left hu hT.pos hT.small hT.left hn h₁ hi ht
  have hg (t : ℕ) (ht : t ≤ H) := term_bound h.left hu hT.pos hT.small hT.left hn h₂ hj ht
  have hw (t : ℕ) (ht : t ≤ H) := exp_bound hT.pos hT.small hn h₃ hk ht
  have hH : H+1 ≤ 2^m := by omega
  have hs := conv_bound (conv_bound hf hg hH) hw hH r hr n he
  rw [coeff_C_mul] at hs
  rw [Nat.cast_pow,pow_succ,pow_two,basis]
  refine hs.mono ?_
  unfold expense jetBudget
  ring_nf
  omega

omit [CharZero K] in
private theorem coeff_poly_scaled (T : Input K) (c : Table L) (d : K) (r n : ℕ) :
    d * (T.poly c r).coeff n = ∑ i, ∑ j, ∑ k, (c i j k:K) * (d * (T.basis i.val j.val k.val r).coeff n) := by
  simp only [poly,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,mul_left_comm d]

include h hu hT hn in
theorem Realizes.poly_bound {c : Table L} (hc : ∀ i j k, |c i j k| ≤ 2^b)
    {r : ℕ} (hr : r ≤ H) (n : ℕ) :
    Sized (((RayInput.denominator a L H ^ 3:ℕ):K) * (T.poly c r).coeff n) (3*m+b+jetBudget L H m) := by
  rw [coeff_poly_scaled,show 3*m+b+jetBudget L H m = m+(m+(m+(b+jetBudget L H m))) by omega]
  have hd : Fintype.card (Fin (L+1)) ≤ 2^m := by rw [Fintype.card_fin]; omega
  refine Sized.sum (fun i => Sized.sum (fun j => Sized.sum (fun k => ?_) hd) hd) hd
  exact (Sized.int (hc i j k)).mul
    (h.basis_bound hu hT hn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ k.isLt) hr n)

include h hu hT hn in
/-- Vanishing to order H simultaneously at all complex slopes.
The unknown table has rational integer coefficients. -/
theorem Realizes.exists_auxiliary [NumberField K]
    (hr : 6 * Module.finrank ℚ K * H^2 < (L+1)^3) :
    ∃ c : Table L, c ≠ 0 ∧ (∀ i j k, |c i j k| ≤ 2^(jetBudget L H m + 3)) ∧
      ∀ r < H, T.poly c r = 0 := by
  let d := RayInput.denominator a L H ^ 3
  have hd : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos (denominator_pos hT.pos L H) _).ne'
  let J := Fin (L+1) × Fin (L+1) × Fin (L+1)
  let A := fun (x : Fin H × Fin H) (y : J) => (d:K) * (T.basis y.1 y.2.1 y.2.2 x.1).coeff x.2
  have hA (x : Fin H × Fin H) (y : J) : Sized (A x y) (jetBudget L H m) :=
    h.basis_bound hu hT hn (Nat.le_of_lt_succ y.1.isLt) (Nat.le_of_lt_succ y.2.1.isLt)
      (Nat.le_of_lt_succ y.2.2.isLt) x.1.isLt.le x.2
  have hJ : Fintype.card J = (L+1)^3 := by simp only [J,Fintype.card_prod,Fintype.card_fin]; ring
  have hcost : Fintype.card J ≤ 2^(jetBudget L H m) := by
    rw [hJ]
    refine (Nat.pow_le_pow_left (by omega : L+1 ≤ 2^m) 3).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold jetBudget
    ring_nf
    omega
  obtain ⟨c,hc,hb,he⟩ := exists_small_kernel A hA hcost
    (by simpa only [hJ,Fintype.card_prod,Fintype.card_fin,pow_two] using hr)
  let t : Table L := fun i j k => c (i,j,k)
  have ht : t ≠ 0 := by
    intro hz
    apply hc
    funext y
    exact congrFun (congrFun (congrFun hz y.1) y.2.1) y.2.2
  refine ⟨t,ht,fun i j k => hb (i,j,k),?_⟩
  intro r hr'
  ext n
  rw [coeff_zero]
  by_cases hn' : n < H
  · have hz := he (⟨r,hr'⟩,⟨n,hn'⟩)
    simp only [J,A,Fintype.sum_prod_type] at hz
    apply (mul_eq_zero.mp ?_).resolve_left hd
    rw [coeff_poly_scaled]
    exact hz
  exact coeff_eq_zero_of_natDegree_lt ((T.poly_degree t r).trans_lt (by omega))

end Input
end
end ZilberPink.Schneider.ExpPeriod.Vector
