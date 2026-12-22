import ZilberPink.HeckeRatio.Truncation
import ZilberPink.HeckeRatio.Bounds

/-!
# Eliminating one coordinate of a Laurent jet

Write s = 1/X and v = X/Y. A fixed discriminant ratio L
determines v to arbitrary order in s. For each truncation
the implicit equation has linear part v - L. Iteration in
the polynomial ring suffices, without choosing branches of a
possibly singular plane curve.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Polynomial Node.HeckeTarget
noncomputable section

abbrev Pol := Polynomial Coeff
abbrev PairPol := Polynomial Pol

def ev (s v : ℂ) : PairPol →+* ℂ := eval₂RingHom (aeval s).toRingHom v

@[simp] theorem ev_C (s v : ℂ) (p : Pol) : ev s v (C p) = aeval s p := eval₂_C ..
@[simp] theorem ev_X (s v : ℂ) : ev s v X = v := eval₂_X ..

def diagonal (p : Pol) : PairPol := p.eval₂ (C.comp C) (C X * X)

theorem ev_diagonal (s v : ℂ) (p : Pol) : ev s v (diagonal p) = aeval (s*v) p := by
  have h : (ev s v).comp (C.comp C) = algebraMap Coeff ℂ := by ext a;simp
  rw [diagonal,hom_eval₂,h,map_mul,ev_C,aeval_X,ev_X,aeval_def]

private def a (k : ℕ) : Coeff :=
  ⟨advance k (poly k),mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ _ from (show IsIntegral ℤ _ from advance_mem k).tower_top).isAlgebraic⟩

def trunc : ℕ → Pol
  | 0 => 1
  | k+1 => trunc k + C (a k)*X^(k+1)

theorem trunc_zero (k : ℕ) : (trunc k).eval 0 = 1 := by
  induction k with
  | zero => simp [trunc]
  | succ k ih => simp [trunc,ih]

theorem trunc_eval (k : ℕ) {s : ℂ} (h : s ≠ 0) :
    aeval s (trunc k) = part k s⁻¹ := by
  induction k with
  | zero => simp [trunc,part,poly]
  | succ k ih =>
    rw [trunc,map_add,map_mul,map_pow,aeval_X,aeval_C,ih,part_succ k (inv_ne_zero h),inv_pow,div_inv_eq_mul]
    rfl

def test (k : ℕ) (l : Coeff) : PairPol := X * diagonal (trunc k) - C (C l * trunc k)

theorem test_eval (k : ℕ) (l : Coeff) (s v : ℂ) :
    ev s v (test k l) = v*aeval (s*v) (trunc k) - (l:ℂ)*aeval s (trunc k) := by
  rw [test,map_sub,map_mul,ev_X,ev_diagonal,ev_C,map_mul,aeval_C]
  rfl

theorem test_linear (k : ℕ) (l : Coeff) :
    ∃ H : PairPol, test k l = X-C (C l)-C X*H := by
  obtain ⟨u,h⟩ : X ∣ trunc k - 1 := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero,eval_sub,trunc_zero,eval_one,sub_self])
  have hu := sub_eq_iff_eq_add.mp h
  refine ⟨C (C l*u)-X^2*diagonal u,?_⟩
  unfold test diagonal
  rw [hu,eval₂_add,eval₂_mul,eval₂_X,eval₂_one]
  simp only [map_mul,map_add,map_one]
  ring

private theorem difference (p : PairPol) (A : Pol) : X-C A ∣ p-C (p.eval A) := by
  apply dvd_iff_isRoot.mpr
  simp [IsRoot]

private theorem iterate (k : ℕ) (l : Coeff) (n : ℕ) :
    ∃ (p : Pol) (A B : PairPol), X-C p = test k l*A+(C X)^n*B := by
  obtain ⟨H,hH⟩ := test_linear k l
  induction n with
  | zero => exact ⟨0,0,X,by simp⟩
  | succ n ih =>
    obtain ⟨p,A,B,he⟩ := ih
    obtain ⟨D,hD⟩ := difference H p
    refine ⟨C l+X*H.eval p,1+C X*D*A,D*B,?_⟩
    rw [map_add,map_mul,pow_succ]
    linear_combination (C X)*hD + C X*D*he - hH

theorem eliminate (G : PairPol) (k : ℕ) (l : Coeff) :
    ∃ (p : Pol) (A B : PairPol), G-C p = test k l*A+(C X)^(k+1)*B := by
  obtain ⟨q,A,B,he⟩ := iterate k l (k+1)
  obtain ⟨D,hD⟩ := difference G q
  exact ⟨G.eval q,A*D,B*D,by rw [hD,he];ring⟩

end
end ZilberPink.Legendre.CM.DiscPart.Plane

/-!
# A nonzero coefficient at a fixed discriminant ratio

Along the exact complex branch the polynomial jet has error o(s^k).
The order of the curve equation on that branch bounds the precision
needed for an algebraic elimination certificate.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Polynomial Filter Node.HeckeTarget
open scoped Topology
noncomputable section

private theorem analytic_pol (p : Pol) : AnalyticAt ℂ (fun s : ℂ => aeval s p) 0 := by
  have h : AnalyticAt ℂ (p.map (algebraMap Coeff ℂ)).eval 0 := analyticAt_id.aeval_polynomial _
  rw [show (p.map (algebraMap Coeff ℂ)).eval = fun s : ℂ => aeval s p from funext (fun _ => eval_map _ _)] at h
  exact h

theorem analytic_ev {v : ℂ → ℂ} (h : AnalyticAt ℂ v 0) (G : PairPol) :
    AnalyticAt ℂ (fun s => ev s (v s) G) 0 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | monomial n a =>
    simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,ev_C,ev_X]
    exact (analytic_pol a).mul (h.pow n)

private theorem trunc_disc {z s : ℂ} (hs : s ≠ 0) (hz : Delta.J z = s⁻¹) (k : ℕ) :
    aeval s (trunc k) = s⁻¹ * Delta.disc z - s^k*remainder k (poly k) z := by
  rw [trunc_eval k hs,part,remainder,hz,pow_succ,inv_pow]
  field_simp;ring

structure Branch (G : PairPol) (l : Coeff) where
  z : ℂ → ℂ
  w : ℂ → ℂ
  v : ℂ → ℂ
  high_z : Tendsto (fun s => (z s).im) (𝓝[≠] 0) atTop
  high_w : Tendsto (fun s => (w s).im) (𝓝[≠] 0) atTop
  analytic : AnalyticAt ℂ v 0
  unit : v 0 ≠ 0
  values : ∀ᶠ s in 𝓝[≠] (0:ℂ), Delta.J (z s) = s⁻¹ ∧ Delta.J (w s) = (s*v s)⁻¹ ∧
    Node.disc (w s) = (l:ℂ) * Node.disc (z s)
  avoids : ¬ ∀ᶠ s in 𝓝[≠] (0:ℂ), ev s (v s) G = 0

variable {G : PairPol} {l : Coeff}

private theorem Branch.test_limit (M : Branch G l) (k : ℕ) :
    Tendsto (fun s => ev s (M.v s) (test k l) / s^k) (𝓝[≠] 0) (𝓝 0) := by
  have rem (z : ℂ → ℂ) (hz : Tendsto (fun s => (z s).im) (𝓝[≠] 0) atTop) :
      Tendsto (fun s => remainder k (poly k) (z s)) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto z (𝓝[≠] 0) cusp := tendsto_comap_iff.mpr hz
    simpa only [Function.comp_def,cleared,pow_zero,one_mul] using (remainder_term k).limit.comp h
  have hw := M.analytic.continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hh := ((rem M.z M.high_z).const_mul (l:ℂ)).sub ((hw.pow (k+1)).mul (rem M.w M.high_w))
  rw [mul_zero,mul_zero,sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hw.eventually_ne M.unit,M.values,
    M.high_z.eventually (eventually_gt_atTop 0),M.high_w.eventually (eventually_gt_atTop 0)]
    with s hs hv he hz hw
  have hs' : s ≠ 0 := hs
  have hd (a : ℂ) (ha : 0 < a.im) : Node.disc a = Delta.disc a := by
    rw [Node.disc,Node.lift,UpperHalfPlane.ofComplex_apply_of_im_pos ha]
    rfl
  have hu := he.2.2
  rw [hd _ hz,hd _ hw] at hu
  rw [test_eval,trunc_disc hs' he.1 k,trunc_disc (mul_ne_zero hs' hv) he.2.1 k,hu,mul_pow,pow_succ]
  field_simp;ring

theorem Branch.certificate (M : Branch G l) :
    ∃ (k i : ℕ) (p : Pol) (A B : PairPol), i ≤ k ∧ p.eval 0 ≠ 0 ∧
      G - C (X^i * p) = test k l*A + (C X)^(k+1)*B := by
  have hn : ¬ ∀ᶠ s in 𝓝 (0:ℂ), ev s (M.v s) G = 0 := fun h => M.avoids (h.filter_mono nhdsWithin_le_nhds)
  obtain ⟨k,g,hg,hg₀,hge⟩ := (analytic_ev M.analytic G).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  obtain ⟨p,A,B,hp⟩ := eliminate G k l
  have h : ¬ X^(k+1) ∣ p := by
    rintro ⟨U,rfl⟩
    have he : 𝓝[≠] (0:ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
    have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left he
    have hv (P : PairPol) := (analytic_ev M.analytic P).continuousAt.tendsto.mono_left he
    have hh := ((M.test_limit k).mul (hv A)).add (hid.mul (hv (B+C U)))
    rw [zero_mul,zero_mul,add_zero] at hh
    apply hg₀
    apply tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left he)
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin,hge.filter_mono he] with s hs hv
    have hs' : s ≠ 0 := hs
    have ht := congrArg (ev s (M.v s)) hp
    simp only [map_add,map_sub,map_pow,map_mul,ev_C,aeval_X] at ht ⊢
    simp only [sub_zero,smul_eq_mul] at hv
    rw [hv,pow_succ] at ht
    field_simp
    linear_combination -ht
  obtain ⟨E,hE,hE'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p
    (fun he => h (by simp [he])) 0
  have hi : rootMultiplicity 0 p ≤ k := by
    by_contra hi'
    apply h
    exact (pow_dvd_pow X (show k+1 ≤ rootMultiplicity 0 p by omega)).trans (by simpa using pow_rootMultiplicity_dvd p 0)
  rw [map_zero,sub_zero] at hE
  exact ⟨k,_,E,A,B,hi,fun he => hE' (dvd_iff_isRoot.mpr he),by rw [←hE];exact hp⟩

end
end ZilberPink.Legendre.CM.DiscPart.Plane

/-!
# Equation in reciprocal and ratio coordinates
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Node.HeckeTarget Polynomial
noncomputable section

abbrev Curve := MvPolynomial (Fin 2) Coeff

def equation (F : Curve) (d : ℕ) : PairPol :=
  ∑ i ∈ F.support, C (C (F.coeff i)) * (C X)^(d-(i 0+i 1)) * X^(d-i 1)

def initial (G : PairPol) := G.map (evalRingHom 0)

private theorem size {F : Curve} {i : Fin 2 →₀ ℕ} (h : i ∈ F.support) :
    i 0+i 1 ≤ F.totalDegree := by
  have he := MvPolynomial.le_totalDegree h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at he

theorem equation_eval (F : Curve) {d : ℕ} (hd : F.totalDegree ≤ d)
    {s v : ℂ} (hs : s ≠ 0) (hv : v ≠ 0) :
    ev s v (equation F d) = (s*v)^d * MvPolynomial.aeval ![s⁻¹,(s*v)⁻¹] F := by
  rw [equation,map_sum,MvPolynomial.aeval_def,MvPolynomial.eval₂_eq',Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := (size hi).trans hd
  simp only [map_mul,map_pow,ev_C,ev_X,aeval_C,aeval_X,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [pow_sub₀ s hs he,pow_sub₀ v hv (by omega : i 1 ≤ d),pow_add]
  simp only [mul_pow,inv_pow,mul_inv_rev]
  ring

theorem initial_eval (G : PairPol) (v : ℂ) : aeval v (initial G) = ev 0 v G := by
  have h : (algebraMap Coeff ℂ).comp (evalRingHom 0) = (aeval (0:ℂ)).toRingHom := by
    ext p <;> simp
  rw [aeval_def,initial,eval₂_map,h]
  rfl

theorem initial_ne (F : Curve) {d : ℕ} (hd : F.totalDegree ≤ d)
    (hy : F.coeff (Finsupp.single 1 d) ≠ 0) : initial (equation F d) ≠ 0 := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 1 d
  have h (i : Fin 2 →₀ ℕ) (hi : i ∈ F.support) (hn : i ≠ e) : d-i 1 ≠ 0 := by
    have := (size hi).trans hd
    intro hh
    apply hn
    ext j
    fin_cases j <;> simp [e] <;> omega
  have hz : ev 0 0 (equation F d) = ((F.coeff e:Coeff):ℂ) := by
    rw [equation,map_sum,Finset.sum_eq_single_of_mem e (MvPolynomial.mem_support_iff.mpr hy)]
    · simp [e]
    intro i hi hn
    simp only [map_mul,map_pow,ev_X,zero_pow (h i hi hn),mul_zero]
  intro he
  rw [←initial_eval,he,map_zero] at hz
  exact hy (by exact_mod_cast hz.symm)

theorem initial_difference (G : PairPol) :
    ∃ H : PairPol, G = (initial G).map C + C X * H := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,hB⟩ := hq
    refine ⟨A+B,?_⟩
    rw [show initial (p+q) = initial p+initial q by simp [initial],Polynomial.map_add]
    linear_combination hA+hB
  | monomial n a =>
    obtain ⟨B,hB⟩ : X ∣ a-C (a.eval 0) := X_dvd_iff.mpr (by simp [coeff_zero_eq_eval_zero])
    refine ⟨C B*X^n,?_⟩
    rw [initial,Polynomial.map_monomial,Polynomial.map_monomial]
    change monomial n a = monomial n (C (a.eval 0)) + _
    simp only [←C_mul_X_pow_eq_monomial]
    have h := congrArg (C : Pol →+* PairPol) hB
    rw [map_sub,map_mul] at h
    linear_combination X^n*h

theorem ev_const (s v : ℂ) (p : Pol) : ev s v (p.map C) = aeval v p := by
  change (p.map C).eval₂ (aeval s).toRingHom v = _
  rw [eval₂_map,show (aeval s).toRingHom.comp C = algebraMap Coeff ℂ by ext;simp,aeval_def]

end
end ZilberPink.Legendre.CM.DiscPart.Plane
