import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import ZilberPink.CMHeckeValues
import ZilberPink.CommonPole.IntegralSeries
import ZilberPink.ModularValuationPrime

/-!
# The primitive modular product

At the least positive determinant of a correspondence, a triangular
representative has no common prime divisor. Right translation permutes
those representatives, so the restricted product is modular.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta UpperHalfPlane MatrixGroups
noncomputable section

variable {N : ℕ} {x y : ℂ}

/-- Triangular representatives with no common prime factor in their entries. -/
def primitiveReps (N : ℕ) : Finset (Rep N) := by
  classical
  exact Finset.univ.filter fun A => ∀ q : ℕ, q.Prime → ∀ B : MatZ, A.mat ≠ (q:ℤ) • B

private theorem mem_reps (A : Rep N) :
    A ∈ primitiveReps N ↔ ∀ q : ℕ, q.Prime → ∀ B : MatZ, A.mat ≠ (q:ℤ) • B := by
  simp [primitiveReps]

theorem coprime_of_mem (hN : 0 < N) {A : Rep N} (hA : A ∈ primitiveReps N)
    (he : A.triple.1 = A.triple.2.2) : A.triple.2.1.Coprime A.triple.2.2 := by
  apply Nat.coprime_of_dvd
  rintro q hq ⟨b,hb⟩ ⟨d,hd⟩
  apply (mem_reps A).mp hA q hq !![(d:ℤ),b;0,d]
  obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A.low,←h₁,←h₂,←h₃,he,hb,hd]

private theorem mem_iff {A B : Rep N} (g a : SL(2,ℤ))
    (he : A.mat * (g:MatZ) = (a:MatZ) * B.mat) : A ∈ primitiveReps N ↔ B ∈ primitiveReps N := by
  rw [mem_reps,mem_reps]
  constructor
  · intro h q hq C hc
    apply h q hq ((a:MatZ) * C * (↑g⁻¹:MatZ))
    rw [←Matrix.smul_mul,←Matrix.mul_smul,←hc,←he,mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,mul_one]
  · intro h q hq C hc
    apply h q hq ((↑a⁻¹:MatZ) * (C * (g:MatZ)))
    rw [←Matrix.mul_smul,←Matrix.smul_mul,←hc,he,←mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,one_mul]

theorem primitive_action (hN : 0 < N) (g : SL(2,ℤ)) (z : ℍ) :
    ∃ e : Equiv.Perm (Rep N), (∀ A, A ∈ primitiveReps N ↔ e A ∈ primitiveReps N) ∧
      ∀ A, J (frac A.mat (↑(g • z))) = J (frac (e A).mat z) := by
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  refine ⟨e,?_,?_⟩
  · intro A
    obtain ⟨a,ha⟩ := he A
    exact mem_iff g a ha
  intro A
  obtain ⟨a,ha⟩ := he A
  have hg : 0 < (g:MatZ).det := g.property.symm ▸ zero_lt_one
  rw [←frac_smul,←CM.frac_mul _ hg z.im_pos,ha,modular_J.frac_mul a ((e A).det_pos hN) z.im_pos]

theorem modular_of_action {f : ℂ → ℂ} (ha : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z)
    (ht : ∀ (g : SL(2,ℤ)) (z : ℍ), f (↑(g • z)) = f z) : Modular f := by
  refine ⟨ha,?_,?_⟩
  · intro z hz
    have he := ht ModularGroup.S ⟨z,hz⟩
    rw [modular_S_smul] at he
    simpa [neg_div] using he
  intro z hz
  have he := ht ModularGroup.T ⟨z,hz⟩
  rw [modular_T_smul] at he
  simpa [add_comm] using he

theorem modular_primitive_product (hN : 0 < N) (u c : ℂ) :
    Modular (fun z => c * ∏ A ∈ primitiveReps N, (J z - J (frac A.mat z) + u*(J z+768))) := by
  apply modular_of_action
  · intro z hz
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun A _ => ?_)
    have h := modular_J.analytic z hz
    have k := (modular_J.analytic _ (frac_pos (A.det_pos hN) hz)).comp (analytic_frac (A.det_pos hN) hz)
    exact (h.sub k).add (analyticAt_const.mul (h.add analyticAt_const))
  intro g z
  obtain ⟨e,he,hJ⟩ := primitive_action hN g z
  refine congrArg (c * ·) (Finset.prod_equiv e he fun A _ => ?_)
  rw [modular_J.action,hJ A]

theorem frac_scale (B : MatZ) {q : ℕ} (hq : q ≠ 0) (z : ℂ) :
    frac ((q:ℤ) • B) z = frac B z := by
  have he (i) : row ((q:ℤ) • B) z i = q * row B z i := by
    simp only [row,Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    ring
  rw [frac,he,he,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq)]
  rfl

theorem exists_primitive (hN : 0 < N) (h : Correspondence N x y)
    (hm : ∀ M : ℕ, 0 < M → Correspondence M x y → N ≤ M) :
    ∃ z : ℂ, 0 < z.im ∧ J z+768=x ∧ ∃ A ∈ primitiveReps N, J (frac A.mat z)+768=y := by
  obtain ⟨z,hz,hx,B,hB,hy⟩ := h
  obtain ⟨A,g,hg⟩ := Rep.exists_of_det hN B hB
  rw [hg,modular_J.frac_mul g (A.det_pos hN) hz] at hy
  refine ⟨z,hz,hx,A,(mem_reps A).mpr ?_,hy⟩
  intro q hq C he
  have hd : (q:ℤ)^2*C.det = N := by simpa only [he,Matrix.det_smul,Fintype.card_fin] using A.det
  have hq' : (1:ℤ) < (q:ℤ)^2 := by
    have : (1:ℤ) < q := by exact_mod_cast hq.one_lt
    nlinarith
  have hC : 0 < C.det := pos_of_mul_pos_right (hd.symm ▸ Nat.cast_pos.mpr hN) (zero_lt_one.trans hq').le
  rw [he,frac_scale C hq.ne_zero] at hy
  have hv := hm C.det.toNat (by omega) ⟨z,hz,hx,C,(Int.toNat_of_nonneg hC.le).symm,hy⟩
  have := mul_lt_mul_of_pos_right hq' hC
  rw [one_mul,hd] at this
  omega

/-- Evaluate the cyclotomic polynomial at one, dividing each factor
by `1-ζ` to obtain a finite geometric sum. -/
theorem integral_primePower_quotient {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p^a)) : IsIntegral ℤ ((p:ℂ)/(1-ζ)^(p^a).totient) := by
  have hn : 1 < p^a := one_lt_pow₀ hp.one_lt ha.ne'
  haveI : NeZero (p^a) := ⟨by omega⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have he : (Polynomial.cyclotomic (p^a) ℂ).eval 1 = p := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact Polynomial.eval_one_cyclotomic_prime_pow k
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ,Polynomial.eval_prod] at he
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at he
  change (p:ℂ)/(1-ζ)^(p^a).totient ∈ O
  rw [←he,←hζ.card_primitiveRoots,←Finset.prod_const,←Finset.prod_div_distrib]
  refine O.prod_mem fun w hw => ?_
  obtain ⟨k,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one ((mem_primitiveRoots (by omega)).mp hw).pow_eq_one
  rw [←neg_sub (ζ^k),←neg_sub ζ,neg_div_neg_eq,←geom_sum_eq (hζ.ne_one hn)]
  exact O.sum_mem fun i _ => O.pow_mem (root_integral (by omega) hζ.pow_eq_one) i

end
end ZilberPink.Legendre.ModularValuation

/-! Two distinct nearby modular values outside a valuation ring
can match only at a least index supported at its residue prime. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta IsogenyHeight
noncomputable section

variable (V : ValuationSubring ℂ) {p q n N : ℕ} {x y ζ : ℂ}

theorem prime_eq_of_nonunits (hp : p.Prime) (hq : q.Prime)
    (h₁ : (p:ℂ) ∈ V.nonunits) (h₂ : (q:ℂ) ∈ V.nonunits) : p = q := by
  by_contra he
  have hc := hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp he)
  have ha := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one] at ha
  have ha' : (1:ℂ) = p*(Nat.gcdA p q:ℂ) + q*(Nat.gcdB p q:ℂ) := by exact_mod_cast ha
  have hh : (1:ℂ) ∈ V.nonunits := by
    rw [ha']
    simpa only [zsmul_eq_mul,mul_comm] using
      V.nonunits.add_mem (V.nonunits.zsmul_mem h₁ (Nat.gcdA p q)) (V.nonunits.zsmul_mem h₂ (Nat.gcdB p q))
  simp [V.mem_nonunits_iff_or,V.one_mem] at hh

private theorem support (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) (h : 1-ζ ∈ V.nonunits)
    (hq : q.Prime) (hd : q ∣ n) : (q:ℂ) ∈ V.nonunits := by
  obtain ⟨d,hd⟩ := hd
  have ha : 0 < d := Nat.pos_of_ne_zero (by rintro rfl;simp [hd] at hn)
  have hb : d < n := by rw [hd];nlinarith only [ha,hq.one_lt]
  have hr : (ζ^d)^q = 1 := by rw [←pow_mul,mul_comm,←hd,hζ.pow_eq_one]
  have hne := hζ.pow_ne_one_of_pos_of_lt ha.ne' hb
  have hmem : ζ ∈ V := by
    simpa using V.toSubring.sub_mem V.one_mem (V.nonunits_subset h)
  have powmem (i : ℕ) : 1-ζ^i ∈ V.nonunits := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,show 1-ζ^i*ζ=(1-ζ)+ζ*(1-ζ^i) by ring]
      exact V.nonunits.add_mem h (mul_nonunit V hmem ih)
  have he : (q:ℂ) = ∑ i ∈ Finset.range q, (1-(ζ^d)^i) := by
    rw [Finset.sum_sub_distrib,geom_sum_eq hne,hr];simp
  rw [he]
  exact V.nonunits.sum_mem fun i _ => by rw [←pow_mul];exact powmem _

theorem primitive_phase (hN : 0 < N) (h : Correspondence N x y)
    (hm : ∀ M : ℕ, 0 < M → Correspondence M x y → N ≤ M)
    (hne : x ≠ y) (hx : x ∉ V) (hu : (y-x)/x ∈ V.nonunits) :
    ∃ n : ℕ, 1 < n ∧ N = n^2 ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧
      1-ζ ∈ V.nonunits ∧ (1-ζ)/((y-x)/x) ∈ V := by
  obtain ⟨z,hz,hx',B,hB,he⟩ := exists_primitive hN h hm
  have hx0 : x ≠ 0 := fun h₀ => hx (h₀ ▸ V.zero_mem)
  let u := (y-x)/x
  have h₀ : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) hx0
  have hf : (∏ A ∈ primitiveReps N, ((J z-J (frac A.mat z))+u*(J z+768))) = 0 := by
    apply Finset.prod_eq_zero hB
    rw [hx',show u*x = y-x from div_mul_cancel₀ _ hx0,←he,←hx']
    ring
  obtain ⟨A,hA,heq,hs,hg⟩ := phase_obstruction V hN (primitiveReps N)
    hu h₀ (modular_primitive_product hN u) hz (hx' ▸ hx) hf
  let n := A.triple.2.2
  have hd : 0 < n := Nat.zero_lt_of_lt (A.triple_prop hN).2
  have hr : IsPrimitiveRoot (Q n 1^2) n := by
    simpa using (Q_root hd).pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 _)
  have ha : IsPrimitiveRoot A.phase n :=
    hr.pow_of_coprime A.triple.2.1 (coprime_of_mem hN hA heq)
  have hn : 1 < n := by
    by_contra hn
    have hh : n = 1 := by omega
    exact hs (by simpa [hh] using ha.pow_eq_one)
  have hi : (1-A.phase⁻¹)/u ∈ V := by
    rw [V.mem_nonunits_iff_or,not_or,not_not,inv_div] at hg
    exact hg.2
  refine ⟨n,hn,?_,A.phase⁻¹,ha.inv,?_,hi⟩
  · simpa only [n,pow_two,heq] using (A.triple_prop hN).1.symm
  rw [← div_mul_cancel₀ (1-A.phase⁻¹) h₀]
  exact mul_nonunit V hi hu

theorem close_support (hN : 0 < N) (h : Correspondence N x y)
    (hm : ∀ M : ℕ, 0 < M → Correspondence M x y → N ≤ M)
    (hne : x ≠ y) (hx : x ∉ V) (hu : (y-x)/x ∈ V.nonunits) :
    ∃ p a : ℕ, p.Prime ∧ (p:ℂ) ∈ V.nonunits ∧ 0 < a ∧ N = (p^a)^2 ∧
      (p:ℂ)/((y-x)/x)^(p^a).totient ∈ V := by
  obtain ⟨n,hn,hN',ζ,hζ,hg,hi⟩ := primitive_phase V hN h hm hne hx hu
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have h₁ := support V hn hζ hg hp hd
  let a := n.primeFactorsList.length
  have he : n = p^a := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun hq hq' => prime_eq_of_nonunits V hq hp (support V hn hζ hg hq hq') h₁)
  have ha : 0 < a := by
    by_contra! hh
    rw [show a=0 by omega,pow_zero] at he
    omega
  refine ⟨p,a,hp,h₁,ha,hN'.trans (by rw [he]),?_⟩
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hc := mem_of_integral V.toSubring (integral_primePower_quotient hp ha (he ▸ hζ))
  have hs := V.toSubring.mul_mem hc (V.toSubring.pow_mem hi (p^a).totient)
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (hζ.ne_one hn).symm))] at hs
  exact hs

end
end ZilberPink.Legendre.ModularValuation

/-!
# A lower bound on algebraic degree from a valuation

If `u` has positive valuation and `u^r` divides the rational prime
`p` in the valuation ring, then its degree over the rationals is
at least `r`. There is no height hypothesis.
-/

namespace ZilberPink.Legendre.ModularValuation

open Polynomial
noncomputable section

private theorem primitive_relation {u : ℂ} (ha : IsIntegral ℚ u) :
    ∃ P : Polynomial ℤ, P.IsPrimitive ∧ P.natDegree ≤ (minpoly ℚ u).natDegree ∧ aeval u P = 0 := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ u)
  have hn : Q ≠ 0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr (minpoly.ne_zero ha)
  have hd : Q.natDegree ≤ (minpoly ℚ u).natDegree := le_natDegree_of_mem_supp _
    (IsLocalization.integerNormalization_support _ _ (natDegree_mem_support_of_nonzero hn))
  refine ⟨Q.primPart,Q.isPrimitive_primPart,Q.natDegree_primPart.trans_le hd,?_⟩
  have he : aeval u Q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ u)
  have hc : Q.content ≠ 0 := fun h => hn (by rw [Q.eq_C_content_mul_primPart,h,map_zero,zero_mul])
  rw [Q.eq_C_content_mul_primPart,map_mul,aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hc)

/-- Divide a primitive relation by the first power whose coefficient
is prime to `p`. If its degree is less than `r`, every other term
of the quotient belongs to the maximal ideal. -/
theorem degree_of_local (V : ValuationSubring ℂ) {p r : ℕ} {u : ℂ} (hp : p.Prime)
    (hm : (p:ℂ) ∈ V.nonunits) (h0 : u ≠ 0) (hu : u ∈ V.nonunits)
    (h : (p:ℂ)/u^r ∈ V) (ha : IsIntegral ℚ u) : r ≤ (minpoly ℚ u).natDegree := by
  by_contra! hn
  obtain ⟨P,hP,hd,he⟩ := primitive_relation ha
  have hr := hd.trans_lt hn
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hex : ∃ i, ¬(p:ℤ) ∣ P.coeff i := by
    by_contra! hh
    exact hp'.2.1 (isPrimitive_iff_isUnit_of_C_dvd.mp hP _ ((C_dvd_iff_dvd_coeff _ P).mpr hh))
  let i := Nat.find hex
  have hi : ¬(p:ℤ) ∣ P.coeff i := Nat.find_spec hex
  have hir : i < r := by
    by_contra! hh
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt (hr.trans_le hh)]; exact dvd_zero _)
  have hpow (j : ℕ) : u^j ∈ V := V.toSubring.pow_mem (V.nonunits_subset hu) j
  have hpos {j : ℕ} (hj : 0 < j) : u^j ∈ V.nonunits := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    exact mul_nonunit V (hpow n) hu
  let A := fun j => (P.coeff j:ℂ)*u^j/u^i
  have he' : ∑ j ∈ Finset.range r, A j = 0 := by
    rw [aeval_eq_sum_range' hr] at he
    simp only [zsmul_eq_mul] at he
    simp only [A,←Finset.sum_div,he,zero_div]
  have hother (j : ℕ) (hj : j ≠ i) : A j ∈ V.nonunits := by
    rcases lt_or_gt_of_ne hj with hl|hl
    · obtain ⟨q,hq⟩ := not_not.mp (Nat.find_min hex hl)
      have heq : A j = ((p:ℂ)/u^r * (q:ℂ) * u^j) * u^(r-i) := by
        unfold A
        rw [hq,Int.cast_mul,Int.cast_natCast,pow_sub₀ u h0 hir.le]
        field_simp
      rw [heq]
      exact mul_nonunit V (V.toSubring.mul_mem (V.toSubring.mul_mem h (intCast_mem _ q)) (hpow j))
        (hpos (Nat.sub_pos_of_lt hir))
    have heq : A j = (P.coeff j:ℂ)*u^(j-i) := by
      rw [pow_sub₀ u h0 hl.le]; unfold A; ring
    rw [heq]
    exact mul_nonunit V (intCast_mem V.toSubring _) (hpos (Nat.sub_pos_of_lt hl))
  have hsum : ∑ j ∈ (Finset.range r).erase i, A j ∈ V.nonunits :=
    V.nonunits.sum_mem (fun j hj => hother j (Finset.mem_erase.mp hj).1)
  rw [←Finset.add_sum_erase _ _ (Finset.mem_range.mpr hir)] at he'
  have hai : A i ∈ V.nonunits := by
    rw [eq_neg_of_add_eq_zero_left he']
    exact V.nonunits.neg_mem hsum
  have hc : (P.coeff i : ℂ) ∈ V.nonunits := by simpa [A,h0] using hai
  obtain ⟨a,b,hab⟩ := (hp'.irreducible.isCoprime_or_dvd (P.coeff i)).resolve_right hi
  have hunit : (1:ℂ) ∈ V.nonunits := by
    have hh : (a:ℂ)*(p:ℂ) + (b:ℂ)*(P.coeff i:ℂ) = 1 := by exact_mod_cast hab
    rw [←hh]
    exact V.nonunits.add_mem (mul_nonunit V (intCast_mem V.toSubring _) hm)
      (mul_nonunit V (intCast_mem V.toSubring _) hc)
  simp [V.mem_nonunits_iff_or,V.one_mem] at hunit

end
end ZilberPink.Legendre.ModularValuation

/-!
# Least Hecke determinants at finite places

At a pole where the relative difference is small, its algebraic
degree controls the minimum determinant. For an integral difference,
the pole forces a global integrality relation on the first invariant.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM
noncomputable section

variable {p a N : ℕ} {x y : ℂ}

theorem square_bound (hp : p.Prime) (ha : 0 < a) {d : ℕ} (hd : (p^a).totient ≤ d) :
    (p^a)^2 ≤ 4*d^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.totient_prime_pow_succ hp] at hd
  have h : p ≤ 2*(p-1) := by have := hp.two_le; omega
  have he : p^(n+1) ≤ 2*d := by
    rw [pow_succ]
    nlinarith only [hd,Nat.mul_le_mul_left (p^n) h]
  simpa only [mul_pow,show 2^2 = 4 from rfl] using Nat.pow_le_pow_left he 2

private theorem same_prime (hp : p.Prime) (ha : 0 < a) {q b : ℕ} (hq : q.Prime)
    (h : (p^a)^2 = (q^b)^2) : p = q ∧ p^a = q^b := by
  have he : p^a = q^b := Nat.pow_left_injective (by decide : 2 ≠ 0) h
  have hd : p ∣ q^b := he ▸ dvd_pow_self p ha.ne'
  exact ⟨(Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd),he⟩

variable (hN : 0 < N) (h : Correspondence N x y)
    (hm : ∀ M : ℕ, 0 < M → Correspondence M x y → N ≤ M) (hne : x ≠ y)
include hN h hm hne

theorem close_index_bound (V : ValuationSubring ℂ) (hx : x ∉ V)
    (hu : (y-x)/x ∈ V.nonunits) (ha : IsIntegral ℚ ((y-x)/x)) :
    N ≤ 4*(minpoly ℚ ((y-x)/x)).natDegree^2 := by
  obtain ⟨p,a,hp,hp',ha',he,hi⟩ := close_support V hN h hm hne hx hu
  have hx0 : x ≠ 0 := fun h₀ => hx (h₀ ▸ V.zero_mem)
  have hu0 := div_ne_zero (sub_ne_zero.mpr hne.symm) hx0
  exact he.le.trans (square_bound hp ha' (degree_of_local V hp hp' hu0 hu hi ha))

theorem close_same_prime (V W : ValuationSubring ℂ) {q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hv : (p:ℂ) ∈ V.nonunits) (hw : (q:ℂ) ∈ W.nonunits)
    (hx : x ∉ V) (hx' : x ∉ W) (hu : (y-x)/x ∈ V.nonunits) (hu' : (y-x)/x ∈ W.nonunits) :
    p = q := by
  obtain ⟨s,a,hs,hs',ha,he,_⟩ := close_support V hN h hm hne hx hu
  obtain ⟨t,b,ht,ht',_,he',_⟩ := close_support W hN h hm hne hx' hu'
  rw [prime_eq_of_nonunits V hp hs hv hs',prime_eq_of_nonunits W hq ht hw ht']
  exact (same_prime hs ha ht (he.symm.trans he')).1

/-- Every pole gives the same prime and the same exponent on the
invariant, because the minimum determinant is independent of the place. -/
theorem integral_difference_index_bound (hx : ¬ IsIntegral ℤ x) (hd : IsIntegral ℤ (y-x)) :
    IsIntegral ℚ x ∧ ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ N = (p^a)^2 ∧
      IsIntegral ℤ ((p:ℂ)*x^(p^a).totient) ∧ N ≤ 4*(minpoly ℚ x).natDegree^2 := by
  have hx0 : x ≠ 0 := fun h₀ => hx (h₀ ▸ isIntegral_zero)
  have hloc (V : ValuationSubring ℂ) (hv : x ∉ V) :
      ∃ p a : ℕ, p.Prime ∧ (p:ℂ) ∈ V.nonunits ∧ 0 < a ∧ N = (p^a)^2 ∧
        (p:ℂ)*x^(p^a).totient ∈ V := by
    haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
    have hy := mem_of_integral V.toSubring hd
    have hu : (y-x)/x ∈ V.nonunits := mul_nonunit V hy (V.inv_mem_nonunits_iff.mpr (.inr hv))
    obtain ⟨p,a,hp,hm',ha,he,hh⟩ := close_support V hN h hm hne hv hu
    refine ⟨p,a,hp,hm',ha,he,?_⟩
    have hj := V.toSubring.mul_mem hh (V.toSubring.pow_mem hy (p^a).totient)
    rw [div_pow,div_div_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))] at hj
    exact hj
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (show x ∉ O.toSubring from hx)
  obtain ⟨p,a,hp,hp',ha,he,hi⟩ := hloc V hv
  have hj : IsIntegral ℤ ((p:ℂ)*x^(p^a).totient) := by
    change (p:ℂ)*x^(p^a).totient ∈ O.toSubring
    by_contra hh
    obtain ⟨W,_,hw⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hh
    have hw' : x ∉ W := fun h' => hw (W.toSubring.mul_mem (natCast_mem W.toSubring p) (W.toSubring.pow_mem h' _))
    obtain ⟨q,b,hq,_,_,he',hj⟩ := hloc W hw'
    obtain ⟨hpq,hab⟩ := same_prime hp ha hq (he.symm.trans he')
    exact hw (by rwa [hab,hpq])
  have hx' : IsIntegral ℚ x := by
    apply IsIntegral.of_pow (Nat.totient_pos.mpr (pow_pos hp.pos a))
    have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq : IsIntegral ℚ (p:ℂ) := (integralClosure ℚ ℂ).natCast_mem p
    simpa only [inv_mul_cancel_left₀ hp0] using hq.isAlgebraic.inv.isIntegral.mul (hj.tower_top (A:=ℚ))
  refine ⟨hx',p,a,hp,ha,he,hj,he.le.trans (square_bound hp ha ?_)⟩
  have hi' : (p:ℂ)/(x⁻¹)^(p^a).totient ∈ V := by simpa only [inv_pow,div_inv_eq_mul] using hi
  have hinv := hx'.isAlgebraic.inv.isIntegral
  have ht := degree_of_local V hp hp' (inv_ne_zero hx0) (V.inv_mem_nonunits_iff.mpr (.inr hv)) hi' hinv
  let K := IntermediateField.adjoin ℚ {x}
  letI := IntermediateField.adjoin.finiteDimensional hx'
  have hl : IntermediateField.adjoin ℚ {x⁻¹} ≤ K :=
    IntermediateField.adjoin_simple_le_iff.mpr (K.inv_mem (IntermediateField.mem_adjoin_simple_self ℚ x))
  have hl' := IntermediateField.finrank_le_of_le_right hl
  rw [IntermediateField.adjoin.finrank hinv,show Module.finrank ℚ K = _ from IntermediateField.adjoin.finrank hx'] at hl'
  exact ht.trans hl'

end
end ZilberPink.Legendre.ModularValuation
