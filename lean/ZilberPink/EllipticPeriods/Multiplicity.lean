import ZilberPink.EllipticPeriods.RamifiedContact
import ZilberPink.SchneiderPeriods
import ZilberPink.SchneiderPole
import ZilberPink.SchneiderSmoothPair
import ZilberPink.SchneiderPreserve

/-!
# Exponentials and elliptic periods

A nonzero exponential rate has a period direction along which
the modulus changes. Translating an algebraic relation in that
direction gives infinitely many distinct roots of a specialized
polynomial. We use a regular point to make the specialization
nonzero.
-/

namespace ZilberPink.Schneider.ExpPeriod

open Function Filter Set Polynomial Legendre.AtInfinity
open scoped Topology
noncomputable section

private theorem changing (L : PeriodPair) {q : ℂ} (hq : q ≠ 0) :
    ∃ w ∈ L.lattice, (q*w).re ≠ 0 := by
  by_contra! h
  let A := Complex.reCLM.toLinearMap.comp (LinearMap.mulLeft ℝ q)
  have he : A = 0 := by
    apply L.basis.ext
    intro i
    change (q*L.basis i).re = 0
    apply h
    fin_cases i
    · simpa using L.ω₁_mem_lattice
    simpa using L.ω₂_mem_lattice
  have hn := DFunLike.congr_fun he q⁻¹
  change (q*q⁻¹).re = 0 at hn
  simp [hq] at hn

def wave (x a t : ℂ) := x * Complex.exp (a*t)

theorem wave_analytic (x a t : ℂ) : AnalyticAt ℂ (wave x a) t :=
  analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp

theorem wave_deriv (x a t : ℂ) : HasDerivAt (wave x a) (a*wave x a t) t :=
  ((((hasDerivAt_id' t).const_mul a).cexp).const_mul x).congr_deriv (by unfold wave;ring)

private theorem wave_injective {x a w : ℂ} (hx : x ≠ 0) (hw : (a*w).re ≠ 0) :
    Injective (fun n : ℕ => wave x a (n*w)) := by
  intro n m h
  have he := congrArg norm (mul_left_cancel₀ hx h)
  simp only [Complex.norm_exp,mul_left_comm a] at he
  have hh := Real.exp_injective he
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hh
  exact Nat.cast_injective (mul_right_cancel₀ hw hh)

theorem no_relation (L : PeriodPair) (f : ℂ → ℂ)
    (hf : ∀ z ∉ L.lattice, AnalyticAt ℂ f z)
    (ht : ∀ z w : ℂ, w ∈ L.lattice → f (z+w) = f z)
    {x a b u : ℂ} (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ∉ L.lattice)
    {P : Bivar} (hd : value P.derivative x (f u) ≠ 0) :
    ¬∀ᶠ t in 𝓝 (0:ℂ), value P (wave x a t) (f (u+b*t)) = 0 := by
  intro he
  let S := (fun z : ℂ => u+b*z) ⁻¹' (L.lattice : Set ℂ)
  have hi : Injective (fun z : ℂ => u+b*z) := fun _ _ h => mul_left_cancel₀ hb (add_left_cancel h)
  have hs : S.Countable := (countable_lattice _).preimage hi
  have hz : (0:ℂ) ∈ Sᶜ := by simpa [S] using hu
  have hc := (hs.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun t => value P (wave x a t) (f (u+b*t))) Sᶜ := by
    intro t ht
    exact analyticAt_value (wave_analytic ..)
      ((hf _ ht).comp_of_eq (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) rfl) _
  have he' := hF.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0) analyticOnNhd_const hc hz he
  obtain ⟨w,hw,hw'⟩ := changing L (div_ne_zero ha hb)
  let v := w/b
  have hv : (a*v).re ≠ 0 := by rw [show a*v = (a/b)*w by unfold v;ring];exact hw'
  let p := P.map (evalRingHom (f u))
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (infinite_range_of_injective (wave_injective hx hv)).mono
    rintro _ ⟨n,rfl⟩
    have h₁ : b*((n:ℂ)*v) = n*w := by unfold v;field_simp
    have h₂ : (n:ℂ)*w ∈ L.lattice := by simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hw n
    have h₃ : (n:ℂ)*v ∈ Sᶜ := by
      change u+b*(n*v) ∉ L.lattice
      rw [h₁]
      exact fun h => hu (by simpa using L.lattice.sub_mem h h₂)
    simpa only [h₁,ht _ _ h₂,value,eval₂_eq_eval_map] using he' h₃
  apply hd
  rw [value,eval₂_eq_eval_map,←derivative_map]
  change p.derivative.eval x = 0
  rw [hp,derivative_zero,eval_zero]

end
end ZilberPink.Schneider.ExpPeriod

/-!
# A zero estimate for an exponential and a Weierstrass coordinate

If a mixed irreducible polynomial divides the tangency test,
one sign of the exponential rate gives a local identity at
a smooth point. Period translation rules this out for every
nonzero rate, including for lattices with complex multiplication.
-/

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set Polynomial Legendre.AtInfinity Legendre.CuspBalance
open scoped Topology
noncomputable section

variable (L : PeriodPair) {u a b c x : ℂ}

def line (u b c t : ℂ) := c*L.weierstrassP (u+b*t)

private def expEquation (a : ℂ) := C (a^2)*X^2

private def cubic (b c : ℂ) :=
  C (b^2/c) * (C 4*X^3 - C (L.g₂*c^2)*X - C (L.g₃*c^3))

theorem regular (hu : u ∉ L.lattice) (b : ℂ) : ∀ᶠ t in 𝓝 (0:ℂ), u+b*t ∉ L.lattice := by
  have ht : Tendsto (fun t : ℂ => u+b*t) (𝓝 0) (𝓝 u) := by
    simpa using (show ContinuousAt (fun t : ℂ => u+b*t) 0 by fun_prop).tendsto
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hu)

theorem line_analytic {t : ℂ} (ht : u+b*t ∉ L.lattice) : AnalyticAt ℂ (line L u b c) t :=
  analyticAt_const.mul ((L.analyticOnNhd_weierstrassP _ ht).comp_of_eq
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) rfl)

theorem line_deriv {t : ℂ} (ht : u+b*t ∉ L.lattice) :
    HasDerivAt (line L u b c) (c*b*L.derivWeierstrassP (u+b*t)) t := by
  have h := (L.analyticOnNhd_weierstrassP _ ht).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at h
  have he := (h.comp t (((hasDerivAt_id' t).const_mul b).const_add u)).const_mul c
  exact he.congr_deriv (by ring)

private theorem system (hu : u ∉ L.lattice) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), (deriv (wave x a) t)^2 = (expEquation a).eval (wave x a t) ∧
      (deriv (line L u b c) t)^2 = (cubic L b c).eval (line L u b c t) := by
  filter_upwards [regular L hu b] with t ht
  constructor
  · rw [(wave_deriv ..).deriv,expEquation,eval_mul,eval_pow,eval_X,eval_C,mul_pow]
  rw [(line_deriv L ht).deriv,mul_pow,L.derivWeierstrassP_sq _ ht]
  simp only [cubic,eval_mul,eval_sub,eval_pow,eval_X,eval_C,line]
  field_simp

private theorem direction (q v a : ℂ) (hq : q ≠ 0) (ha : a ≠ 0) :
    ∃ a' : ℂ, a' ≠ 0 ∧ expEquation a' = expEquation a ∧ q*a' - v ≠ 0 := by
  by_cases h : q*a-v = 0
  · refine ⟨-a,neg_ne_zero.mpr ha,by simp [expEquation],fun he => ?_⟩
    apply mul_ne_zero hq ha
    linear_combination (h-he)/2
  exact ⟨a,ha,rfl,h⟩

private theorem transverse (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (P : Bivar)
    (hi : Irreducible P) (hp : 0 < P.natDegree) (hq : 0 < innerDegree P) :
    ¬P ∣ tangency (expEquation a) (cubic L b c) P := by
  intro hd
  obtain ⟨x,y,he,hp,hx⟩ := smooth_pair X_ne_zero hi hp hq
  rw [eval_X] at hx
  obtain ⟨u,hu,hv⟩ := surjective L (y/c)
  have hy : c*L.weierstrassP u = y := by rw [hv,mul_div_cancel₀ _ hc]
  have hy' : line L u b c 0 = y := by simp [line,hy]
  obtain ⟨s,hs,hA,hn⟩ := direction (value P.derivative x y * x)
    (value (partialY P) x y * deriv (line L u b c) 0) a (mul_ne_zero hp hx) ha
  let f := fun z => c*L.weierstrassP z
  have hf (z) (h : z ∉ L.lattice) : AnalyticAt ℂ f z :=
    analyticAt_const.mul (L.analyticOnNhd_weierstrassP _ h)
  have ht (z w : ℂ) (h : w ∈ L.lattice) : f (z+w) = f z :=
    congrArg (c * ·) (L.weierstrassP_add_coe z ⟨w,h⟩)
  apply no_relation L f hf ht hx hs hb hu (P:=P) (by rw [show f u = y from hy];exact hp)
  change ∀ᶠ t in 𝓝 (0:ℂ), value P (wave x s t) (line L u b c t) = 0
  rw [←hA] at hd
  refine preserve hd (wave_analytic x s 0) (line_analytic L (regular L hu b).self_of_nhds)
    ?_ ?_ (system L hu hc)
  · simpa only [wave,mul_zero,Complex.exp_zero,mul_one,hy'] using he
  rw [(wave_deriv ..).deriv,show wave x s 0 = x by simp [wave],hy',mul_comm s x,←mul_assoc]
  exact hn

/-- The scaled elliptic coordinate is nonconstant on each regular germ. -/
theorem line_varies (L : PeriodPair) {u b c z : ℂ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hz : u+b*z ∉ L.lattice) :
    ¬ ∀ᶠ t in 𝓝 z, line L u b c t = line L u b c z := by
  intro h
  let S := (fun t : ℂ => u+b*t) ⁻¹' (L.lattice : Set ℂ)
  have hj : Function.Injective (fun t : ℂ => u+b*t) := fun _ _ he =>
    mul_left_cancel₀ hb (add_left_cancel he)
  have ht := ((countable_lattice L).preimage hj).isConnected_compl_of_one_lt_rank (by simp)
  have ha : AnalyticOnNhd ℂ (line L u b c) Sᶜ := fun _ hx => line_analytic L hx
  have hv := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const ht.isPreconnected hz h
  obtain ⟨v,hv',he⟩ := surjective L (L.weierstrassP (u+b*z)+1)
  let w := (v-u)/b
  have hw : u+b*w = v := by unfold w;rw [mul_div_cancel₀ _ hb,add_sub_cancel]
  have h' := hv (show w ∈ Sᶜ by change u+b*w ∉ L.lattice;rwa [hw])
  unfold line at h'
  simp only [hw,he] at h'
  exact hc (by linear_combination h')

theorem multiplicity (hu : u ∉ L.lattice)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (D : ℕ) (P : Bivar) (hn : P ≠ 0) (hd : P.natDegree ≤ D) (hd' : innerDegree P ≤ D) :
    ∃ k ≤ (D+2)^6, iteratedDeriv k
      (fun t => value P (Complex.exp (a*t)) (c*L.weierstrassP (u+b*t))) 0 ≠ 0 := by
  have h := (regular L hu b).self_of_nhds
  have hf : deriv (wave 1 a) 0 ≠ 0 := by rw [(wave_deriv ..).deriv];simpa [wave] using ha
  have hg := Ramified.ramification (line_analytic L (c:=c) h) (line_varies L hb hc h)
    ((system L (b:=b) (a:=a) (x:=1) hu hc).mono fun _ hz => hz.2)
  simpa only [wave,one_mul,line] using Ramified.multiplicity_bound (expEquation a) (cubic L b c)
    (by unfold expEquation;compute_degree!) (by unfold cubic;compute_degree!) (transverse L ha hb hc)
    (wave 1 a) (line L u b c) (wave_analytic ..) (line_analytic L h) hf hg (system L hu hc)
    D P hn hd hd'

end
end ZilberPink.Schneider.ExpPeriod
