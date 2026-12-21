import ZilberPink.CauchyJetTail
import ZilberPink.Elliptic.Relation
import ZilberPink.FrameTaylorConvolution
import ZilberPink.SchneiderVectorField

/-!
# Arithmetic Taylor coefficients for a scaled elliptic monomial

The speed is kept outside the recurrence. A single common scaling
of the center and the equation clears all denominators apart from
the factorial and explicit powers of the scale.
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {K E : Type} [Field K] [Field E]

/-- The second pair of exponents is zero throughout the recurrence. -/
def jetNumerator (a h x y : K) (i r : ℕ) := flow a h 1 1 x y x y r i 0 0 0

theorem map_jetNumerator (σ : K →+* E) (a h x y : K) (i r : ℕ) :
    σ (jetNumerator a h x y i r) = jetNumerator (σ a) (σ h) (σ x) (σ y) i r := by
  simp only [jetNumerator,map_flow,map_one]

theorem jetNumerator_bound {a h x y : K} {i r m N : ℕ}
    (ha : Sized a m) (hh : Sized h m) (hx : Sized x m) (hy : Sized y m)
    (hN : N+6 ≤ 2^m) (hn : i+2*r ≤ N) :
    Sized (jetNumerator a h x y i r) (m*N+(3*m+3)*r) := by
  have h₁ : Sized (1:K) m := by simpa using Sized.nat (K:=K) (show 1 ≤ 2^m by omega)
  exact flow_bound ha hh h₁ h₁ hx hy hx hy hN hn

namespace Curve

variable (D : Curve) {u a : ℂ}

/-- The second differential equation extends across zeros of the derivative. -/
theorem y_deriv_regular (hu : u ∉ D.L.lattice) :
    HasDerivAt D.yFn ((6*D.xFn u^2-D.G/2)/D.w) u := by
  let S := (D.L.lattice : Set ℂ)ᶜ
  have hc : IsPreconnected S := ((countable_lattice D.L).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  let f := fun z => (6*D.xFn z^2-D.G/2)/D.w
  have hy : AnalyticOnNhd ℂ (deriv D.yFn) S := fun _ hz => (D.y_analytic hz).deriv
  have hf : AnalyticOnNhd ℂ f S := fun _ hz =>
    ((analyticAt_const.mul ((D.x_analytic hz).pow 2)).sub analyticAt_const).div analyticAt_const D.hw
  obtain ⟨v⟩ := D.exists_center
  have he : deriv D.yFn =ᶠ[𝓝 v.z] f := by
    filter_upwards [D.L.isClosed_lattice.isOpen_compl.mem_nhds v.regular,
      (D.y_analytic v.regular).continuousAt.eventually_ne v.hy] with z hz hn
    exact (D.y_deriv hz hn).deriv
  exact (D.y_analytic hu).differentiableAt.hasDerivAt.congr_deriv
    (hy.eqOn_of_preconnected_of_eventuallyEq hf hc v.regular he hu)

/-- Exact integral numerator at an arbitrary complex speed. The scale
can be any nonzero complex number. -/
theorem scaled_monomial_jet (hu : u ∉ D.L.lattice) (ha : a ≠ 0) (β : ℂ) (i r : ℕ) :
    CauchyJet.coefficient (fun t => D.xFn (u+β*t)^i) r * D.w^r * ((r.factorial:ℂ) * a^(i+r)) =
      β^r * jetNumerator a (a^2*(-D.G/2)) (a*D.xFn u) (a*D.yFn u) i r := by
  let X := fun t => a*D.xFn (u+β*t)
  let Y := fun t => a*D.yFn (u+β*t)
  let h := a^2*(-D.G/2)
  let s := β/(a*D.w)
  let F := fun n t => jetNumerator a h (X t) (Y t) i n
  have ht : Tendsto (fun t : ℂ => u+β*t) (𝓝 0) (𝓝 u) := by
    simpa using (show ContinuousAt (fun t : ℂ => u+β*t) 0 by fun_prop).tendsto
  have hd (n : ℕ) : deriv (F n) =ᶠ[𝓝 0] (fun t => s * F (n+1) t) := by
    filter_upwards [ht.eventually (D.L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with t hz
    have he := ((hasDerivAt_id' t).const_mul β).const_add u
    have hx : HasDerivAt X (s*1*a*Y t) t := by
      refine (((D.x_deriv hz).comp t he).const_mul a).congr_deriv ?_
      unfold s Y
      field_simp [ha,D.hw]
    have hy : HasDerivAt Y (s*1*(6*(X t)^2+h)) t := by
      refine (((D.y_deriv_regular hz).comp t he).const_mul a).congr_deriv ?_
      unfold s X h
      field_simp [ha,D.hw]
      ring
    exact (deriv_flow hx hy hx hy n i 0 0 0).deriv
  have hit (n k : ℕ) : iteratedDeriv n (F k) 0 = s^n * F (k+n) 0 := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ',((hd k).iteratedDeriv n).eq_of_nhds,iteratedDeriv_const_mul_field,ih,
        show k+1+n = k+(n+1) by omega,pow_succ',mul_assoc]
  have h₀ : F 0 = fun t => a^i * D.xFn (u+β*t)^i := by
    funext t
    simp only [F,jetNumerator,flow,pow_zero,mul_one,X,mul_pow]
  have he := hit r 0
  rw [h₀,iteratedDeriv_const_mul_field,Nat.zero_add] at he
  simp only [F,s,h,X,Y,mul_zero,add_zero,div_pow,mul_pow] at he
  have hr : (r.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [CauchyJet.coefficient,smul_eq_mul,pow_add]
  field_simp [ha,D.hw,hr] at he ⊢
  linear_combination he

theorem monomial_jet (hu : u ∉ D.L.lattice) (β : ℂ) (i r : ℕ) :
    CauchyJet.coefficient (fun t => D.xFn (u+β*t)^i) r * D.w^r =
      β^r * (jetNumerator 1 (-D.G/2) (D.xFn u) (D.yFn u) i r / (r.factorial:ℂ)) := by
  rw [←mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
  simpa only [one_pow,one_mul,mul_one] using D.scaled_monomial_jet hu one_ne_zero β i r

end Curve
end
end ZilberPink.Schneider

/-!
## Slope polynomials for Taylor coefficients on the isogeny plane

Scaling time by the first Weierstrass dilation leaves only the two
center coordinates and the differential equation of each curve,
together with the two relative speeds, in the coefficient field.
-/

namespace ZilberPink.Schneider.Curve

open Polynomial
noncomputable section

variable {K : Type} [Field K] {σ : K →+* ℂ} {D E : Curve} {u v α β : ℂ}

/-- The initial data for the equation X' = Y, Y' = 6X² + h. -/
structure JetInput (K : Type) where
  x : K
  y : K
  h : K

namespace JetInput

structure Realizes (U : JetInput K) (σ : K →+* ℂ) (D : Curve) (u : ℂ) : Prop where
  x_eq : σ U.x = D.xFn u
  y_eq : σ U.y = D.yFn u
  h_eq : σ U.h = -D.G/2

def entry (U : JetInput K) (i r : ℕ) := jetNumerator 1 U.h U.x U.y i r / (r.factorial:K)

def term (U : JetInput K) (p : K[X]) (i r : ℕ) := C (U.entry i r) * p^r

theorem term_degree (U : JetInput K) {p : K[X]} (hp : p.natDegree ≤ 1) (i r : ℕ) :
    (U.term p i r).natDegree ≤ r := by
  unfold term
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  simpa using Nat.mul_le_mul_left r hp

private theorem scaled_eq (w : ℂ) (f : ℂ → ℂ) (r : ℕ) :
    FrameTaylor.scaled w f r = w^r * CauchyJet.coefficient f r := by
  simp only [FrameTaylor.scaled,OrbitDescent.Jet.coeff,CauchyJet.coefficient,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem Realizes.term_eval {U : JetInput K} (h : U.Realizes σ D u) (hu : u ∉ D.L.lattice)
    {w s t : ℂ} {p : K[X]} (hp : p.eval₂ σ s = w*t/D.w) (i r : ℕ) :
    (U.term p i r).eval₂ σ s = FrameTaylor.scaled w (fun z => D.xFn (u+t*z)^i) r := by
  rw [term,eval₂_mul,eval₂_pow,eval₂_C,hp,entry,map_div₀,map_natCast,map_jetNumerator,map_one,
    h.x_eq,h.y_eq,h.h_eq,scaled_eq,div_pow,mul_pow]
  have he := D.monomial_jet hu t i r
  rw [←mul_div_assoc,div_eq_iff (pow_ne_zero r D.hw)]
  linear_combination -w^r * he

/-- The same factor clears the jet denominators in every embedding.
It suffices to choose an integral scale clearing the three inputs. -/
theorem Realizes.entry_scaled {U : JetInput K} (h : U.Realizes σ D u) (hu : u ∉ D.L.lattice)
    {a : K} (ha : a ≠ 0) (i r : ℕ) :
    U.entry i r * ((r.factorial:K) * a^(i+r)) =
      jetNumerator a (a^2*U.h) (a*U.x) (a*U.y) i r := by
  apply σ.injective
  simp only [entry,map_div₀,map_mul,map_pow,map_jetNumerator,map_natCast,map_one,h.h_eq,h.x_eq,h.y_eq]
  have he := D.scaled_monomial_jet hu (show σ a ≠ 0 by simpa using ha) 1 i r
  rw [D.monomial_jet hu 1 i r] at he
  simpa only [one_pow,one_mul] using he

end JetInput

/-- Both speeds are measured in the arithmetic time of the first curve. -/
structure RayInput (K : Type) where
  left : JetInput K
  right : JetInput K
  a : K
  b : K

namespace RayInput

structure Realizes (T : RayInput K) (σ : K →+* ℂ) (D E : Curve) (u v α β : ℂ) : Prop where
  left : T.left.Realizes σ D u
  right : T.right.Realizes σ E v
  a_eq : σ T.a = D.w * α / E.w
  b_eq : σ T.b = D.w * β / E.w

def speed (T : RayInput K) := C T.a + C T.b * X

def conv (p q : ℕ → K[X]) (r : ℕ) :=
  ∑ m ∈ Finset.range (r+1), p m * q (r-m)

/-- Contribution of a trivariate monomial to the coefficient of order r. -/
def basis (T : RayInput K) (i j k r : ℕ) :=
  conv (conv (T.left.term 1 i) (T.left.term X j)) (T.right.term T.speed k) r

def poly (T : RayInput K) {L : ℕ} (c : Table L) (r : ℕ) :=
  ∑ i, ∑ j, ∑ k, C (c i j k:K) * T.basis i.val j.val k.val r

theorem speed_degree (T : RayInput K) : T.speed.natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem conv_degree {p q : ℕ → K[X]} (hp : ∀ r, (p r).natDegree ≤ r)
    (hq : ∀ r, (q r).natDegree ≤ r) (r : ℕ) : (conv p q r).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro m hm
  exact natDegree_mul_le.trans ((Nat.add_le_add (hp m) (hq (r-m))).trans_eq
    (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hm))))

theorem basis_degree (T : RayInput K) (i j k r : ℕ) : (T.basis i j k r).natDegree ≤ r :=
  conv_degree (conv_degree (T.left.term_degree (by simp) i) (T.left.term_degree (by simp) j))
    (T.right.term_degree T.speed_degree k) r

theorem poly_degree (T : RayInput K) {L : ℕ} (c : Table L) (r : ℕ) :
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

variable {T : RayInput K} (h : T.Realizes σ D E u v α β)
    (hu : u ∉ D.L.lattice) (hv : v ∉ E.L.lattice)

include h hu hv in
theorem Realizes.basis_eval (s : ℂ) (i j k r : ℕ) :
    (T.basis i j k r).eval₂ σ s = FrameTaylor.scaled D.w
      (fun t => D.xFn (u+t)^i * D.xFn (u+s*t)^j * E.xFn (v+(α+β*s)*t)^k) r := by
  have h₁ : (1:K[X]).eval₂ σ s = D.w * 1 / D.w := by simp [D.hw]
  have h₂ : (X:K[X]).eval₂ σ s = D.w * s / D.w := by rw [eval₂_X,mul_div_cancel_left₀ _ D.hw]
  have h₃ : T.speed.eval₂ σ s = D.w * (α+β*s) / E.w := by
    rw [speed,eval₂_add,eval₂_mul,eval₂_C,eval₂_C,eval₂_X,h.a_eq,h.b_eq]
    ring
  have hf := analytic_monomial hu 1 i
  have hg := analytic_monomial hu s j
  have hk := analytic_monomial hv (α+β*s) k
  have hl := conv_eval hf hg (h.left.term_eval hu h₁ i) (h.left.term_eval hu h₂ j)
  have he := conv_eval (hf.fun_mul hg) hk hl (h.right.term_eval hv h₃ k) r
  simpa only [one_mul,basis] using he

private theorem scaled_sum {ι : Type} [Fintype ι] (w : ℂ) (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (r : ℕ) :
    FrameTaylor.scaled w (fun t => ∑ i, f i t) r = ∑ i, FrameTaylor.scaled w (f i) r := by
  unfold FrameTaylor.scaled
  rw [FrameTaylor.coeff_sum _ _ (fun i _ => hf i),Finset.mul_sum]

include h hu hv in
/-- Evaluation at arbitrary slopes includes constant second or third coordinates. -/
theorem Realizes.poly_eval {L : ℕ} (c : Table L) (s : ℂ) (r : ℕ) :
    (T.poly c r).eval₂ σ s = D.w^r * CauchyJet.coefficient (D.ray E c u v α β s) r := by
  let f := fun (i j k : Fin (L+1)) t =>
    D.xFn (u+t)^i.val * D.xFn (u+s*t)^j.val * E.xFn (v+(α+β*s)*t)^k.val
  let g := fun i j k t => (c i j k:ℂ) * f i j k t
  have ha (i j k : Fin (L+1)) : AnalyticAt ℂ (g i j k) 0 := by
    have hi := analytic_monomial hu 1 i.val
    simp only [one_mul] at hi
    exact analyticAt_const.mul ((hi.mul (analytic_monomial hu s j.val)).mul
      (analytic_monomial hv (α+β*s) k.val))
  have hb (i j : Fin (L+1)) : AnalyticAt ℂ (fun t => ∑ k, g i j k t) 0 :=
    Finset.analyticAt_fun_sum _ fun k _ => ha i j k
  have hc (i : Fin (L+1)) : AnalyticAt ℂ (fun t => ∑ j, ∑ k, g i j k t) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => hb i j
  have he : D.ray E c u v α β s = fun t => ∑ i, ∑ j, ∑ k, g i j k t := by
    funext t
    simp only [ray,planeValue,g,f,mul_assoc]
  rw [←JetInput.scaled_eq,he,poly,eval₂_finsetSum,scaled_sum _ _ hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_finsetSum,scaled_sum _ _ (hb i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_finsetSum,scaled_sum _ _ (ha i j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_mul,eval₂_C,map_intCast,h.basis_eval hu hv]
  exact (FrameTaylor.scaled_const_mul D.w _ (f i j k) r).symm

end RayInput
end
end ZilberPink.Schneider.Curve
