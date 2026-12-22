import ZilberPink.FiniteDiscriminant.Arithmetic
import ZilberPink.HeckeRatio.Product

/-! Finite expansions of the nome in the reciprocal shifted invariant. -/

namespace ZilberPink.Legendre.CM.DiscPart

open Filter Function Delta
open scoped Topology
noncomputable section

private theorem name_q (z : ℂ) : Node.q z = Q 1 z ^ 2 := by
  unfold Node.q
  have he : Q 1 z = nome z := by simpa using Q_pow Nat.zero_lt_one z
  rw [he]

private def error (P : Polynomial ℂ) (n : ℕ) (z : ℂ) := J z^n*(Node.q z-P.eval (J z)⁻¹)

private theorem nome_term (n : ℕ) :
    ∃ P : Polynomial ℂ, (∀ i, IsIntegral ℤ (P.coeff i)) ∧ P.eval 0 = 0 ∧ Term (Q 1) 0 (error P n) 0 := by
  induction n with
  | zero =>
    refine ⟨0,fun _ => isIntegral_zero,by simp,?_⟩
    have ht := Q_limit Nat.zero_lt_one
    refine Term.of_eq ((Expansion.parameter ht (.of_forall (Q_ne 1))).pow 2)
      (by simpa using ht.pow 2) (.of_forall fun z => ?_)
    simp [cleared,error,name_q]
  | succ n ih =>
    obtain ⟨P,hP,h₀,h⟩ := ih
    let f := fun z => J z * error P n z
    let a := limUnder cusp f
    have hf : Term (Q 1) 0 f a := by
      apply lower
      · intro z hz
        simp only [f,error,modular_J.shift z hz,name_q,Q_one_neg,neg_sq]
      simpa only [Nat.mul_one,Nat.add_zero,mul_zero] using (generator Nat.zero_lt_one).leading.mul h
    let p := P + Polynomial.monomial (n+1) a
    refine ⟨p,?_,?_,?_⟩
    · intro i
      unfold p
      rw [Polynomial.coeff_add,Polynomial.coeff_monomial]
      split_ifs
      · exact (hP _).add hf.integral
      simpa using hP i
    · simp [p,h₀]
    have h' := hf.sub (Term.const hf.integral)
    rw [sub_self] at h'
    refine Term.of_eq h'.series h'.limit ?_
    filter_upwards [(generator Nat.zero_lt_one).leading.limit.eventually_ne one_ne_zero] with z hz
    have hJ : J z ≠ 0 := right_ne_zero_of_mul hz
    simp only [cleared,pow_zero,one_mul,f,error,p,Polynomial.eval_add,Polynomial.eval_monomial]
    rw [inv_pow,pow_succ]
    field_simp
    ring

theorem approximate_nome (n : ℕ) : ∃ P : Polynomial ℂ,
    (∀ i, IsIntegral ℤ (P.coeff i)) ∧ P.eval 0 = 0 ∧
      Tendsto (fun z => J z^n*(Node.q z-P.eval (J z)⁻¹)) cusp (𝓝 0) := by
  obtain ⟨P,hP,h₀,h⟩ := nome_term n
  exact ⟨P,hP,h₀,h.limit.congr' (.of_forall fun z => by simp [cleared,error])⟩

end
end ZilberPink.Legendre.CM.DiscPart

namespace ZilberPink.Schneider.Tate

open Filter Legendre Legendre.CM Polynomial
open scoped Topology
noncomputable section

def localParam (z : ℂ) := (Delta.J z)⁻¹

theorem unit_limit : Tendsto (fun z => Delta.J z * Node.q z) cusp (𝓝 1) := by
  have h := (Delta.generator Nat.zero_lt_one).leading.limit
  have he (z : ℂ) : Q 1 z = Delta.nome z := by simpa using Delta.Q_pow Nat.zero_lt_one z
  exact h.congr' (.of_forall fun z => by simp only [cleared,he,Node.q];ring)

theorem eventually_regular : ∀ᶠ z in cusp, Delta.J z ≠ 0 := by
  filter_upwards [unit_limit.eventually_ne one_ne_zero] with z hz
  exact left_ne_zero_of_mul hz

theorem param_limit : Tendsto localParam cusp (𝓝 0) := by
  have h := Node.q_limit.div unit_limit one_ne_zero
  rw [zero_div] at h
  refine h.congr' (.of_forall fun z => ?_)
  change Node.q z/(Delta.J z*Node.q z) = (Delta.J z)⁻¹
  rw [div_eq_mul_inv,mul_inv_rev,mul_inv_cancel_left₀ (Node.q_ne z)]

def Near (n : ℕ) (f g : ℂ → ℂ) := Tendsto (fun z => Delta.J z^n * (f z-g z)) cusp (𝓝 0)

variable {n : ℕ} {f g h k : ℂ → ℂ}

theorem Near.eq (h : f =ᶠ[cusp] g) : Near n f g := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with z hz
  simp [hz]

theorem Near.symm (he : Near n f g) : Near n g f := by
  have h := he.neg
  rw [neg_zero] at h
  exact h.congr' (.of_forall fun _ => by ring)

theorem Near.trans (he : Near n f g) (ht : Near n g h) : Near n f h := by
  have h := he.add ht
  rw [zero_add] at h
  exact h.congr' (.of_forall fun _ => by ring)

theorem Near.tendsto {a : ℂ} (he : Near n f g) (hg : Tendsto g cusp (𝓝 a)) : Tendsto f cusp (𝓝 a) := by
  have h := (((param_limit.pow n).mul he).add hg)
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_regular] with z hz
  rw [localParam,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz),sub_add_cancel]

theorem Near.product {a b : ℂ} (he : Near n f g) (ht : Near n h k)
    (hg : Tendsto g cusp (𝓝 a)) (hk : Tendsto k cusp (𝓝 b)) : Near n (f*h) (g*k) := by
  have h := (he.mul (ht.tendsto hk)).add (hg.mul ht)
  rw [zero_mul,mul_zero,zero_add] at h
  exact h.congr' (.of_forall fun _ => by simp only [Pi.mul_apply];ring)

def applyPoly (P : Polynomial ℂ) (z : ℂ) := P.eval (localParam z)
theorem applyPoly_limit (P : Polynomial ℂ) : Tendsto (applyPoly P) cusp (𝓝 (P.eval 0)) :=
  (P.continuous.tendsto 0).comp param_limit

theorem eval_local (d : Disk) {P : Polynomial ℂ} (h : ∀ i, P.coeff i ∈ d.V) : P.eval d.t⁻¹ ∈ d.V := by
  rw [eval_eq_sum_range]
  exact d.V.toSubring.sum_mem fun i _ => d.V.toSubring.mul_mem (h i) (d.V.toSubring.pow_mem d.small i)

theorem eval_gain (d : Disk) {P : Polynomial ℂ} (h : ∀ i, P.coeff i ∈ d.V) (hp : Near n (applyPoly P) 0) :
    d.At n (P.eval d.t⁻¹) := by
  induction n generalizing P with
  | zero => exact d.at_of_mem (eval_local d h)
  | succ n ih =>
    have h₀ : P.eval 0 = 0 := tendsto_nhds_unique (applyPoly_limit P) (hp.tendsto tendsto_const_nhds)
    have he (x : ℂ) : P.eval x = x*P.divX.eval x := by
      have hv := congrArg (eval x) (X_mul_divX_add P)
      simpa only [eval_add,eval_mul,eval_C,eval_X,coeff_zero_eq_eval_zero,h₀,add_zero] using hv.symm
    have hh : Near n (applyPoly P.divX) 0 := by
      refine hp.congr' ?_
      filter_upwards [eventually_regular] with z hz
      simp only [Pi.zero_apply,sub_zero,applyPoly,he,pow_succ,localParam,mul_assoc,mul_inv_cancel_left₀ hz]
    have hv := ih (fun j => by rw [coeff_divX];apply h) hh
    rw [he]
    simpa only [zpow_neg_one,Nat.cast_add,Nat.cast_one,add_comm] using (d.gain 1).mul hv

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Filter Legendre Legendre.CM Polynomial
open scoped Topology
noncomputable section

def Models (d : Disk) (n : ℕ) (f : ℂ → ℂ) (a : ℂ) :=
  ∃ P : Polynomial ℂ, (∀ j, P.coeff j ∈ d.V) ∧ Near n f (applyPoly P) ∧ a = P.eval d.t⁻¹

namespace Models
variable {n : ℕ} {d : Disk} {a b : ℂ} {f g : ℂ → ℂ}

theorem mem (h : Models d n f a) : a ∈ d.V := by
  obtain ⟨P,hp,_,rfl⟩ := h
  exact eval_local d hp

theorem gain (h : Models d n f a) (he : Near n f 0) : d.At n a := by
  obtain ⟨P,hp,hf,rfl⟩ := h
  exact eval_gain d hp (hf.symm.trans he)

theorem near (h : Models d n f a) (he : Near n g f) : Models d n g a := by
  obtain ⟨P,hp,hf,rfl⟩ := h
  exact ⟨P,hp,he.trans hf,rfl⟩

theorem congr (h : Models d n f a) (he : f =ᶠ[cusp] g) : Models d n g a :=
  h.near (Near.eq he.symm)

theorem constant (ha : a ∈ d.V) : Models d n (fun _ => a) a := by
  refine ⟨C a,?_,.eq (.of_forall fun _ => (eval_C ..).symm),(eval_C ..).symm⟩
  intro j
  rw [coeff_C]
  split_ifs
  · exact ha
  exact d.V.zero_mem

theorem int (m : ℤ) : Models d n (fun _ => (m:ℂ)) m := constant (intCast_mem d.V.toSubring _)
theorem nat (m : ℕ) : Models d n (fun _ => (m:ℂ)) m := constant (natCast_mem d.V.toSubring _)
theorem zero : Models d n 0 0 := constant d.V.zero_mem
theorem one : Models d n 1 1 := constant d.V.one_mem

theorem param : Models d n localParam d.t⁻¹ := by
  refine ⟨X,fun j => ?_,.eq (.of_forall fun _ => (eval_X ..).symm),(eval_X ..).symm⟩
  rw [coeff_X]
  split_ifs
  · exact d.V.one_mem
  exact d.V.zero_mem

theorem add (h : Models d n f a) (k : Models d n g b) : Models d n (fun z => f z+g z) (a+b) := by
  obtain ⟨P,hp,hf,rfl⟩ := h
  obtain ⟨Q,hq,hg,rfl⟩ := k
  refine ⟨P+Q,fun j => by rw [coeff_add];exact d.V.toSubring.add_mem (hp j) (hq j),?_,(eval_add ..).symm⟩
  have hh := Filter.Tendsto.add hf hg
  rw [zero_add] at hh
  exact hh.congr' (.of_forall fun z => by simp only [applyPoly,eval_add];ring)

theorem neg (h : Models d n f a) : Models d n (fun z => -f z) (-a) := by
  obtain ⟨P,hp,hf,rfl⟩ := h
  refine ⟨-P,fun j => by rw [coeff_neg];exact d.V.toSubring.neg_mem (hp j),?_,(eval_neg ..).symm⟩
  have hh := Filter.Tendsto.neg hf
  rw [neg_zero] at hh
  exact hh.congr' (.of_forall fun z => by simp only [applyPoly,eval_neg];ring)

theorem sub (h : Models d n f a) (k : Models d n g b) : Models d n (fun z => f z-g z) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Models d n f a) (k : Models d n g b) : Models d n (fun z => f z*g z) (a*b) := by
  obtain ⟨P,hp,hf,rfl⟩ := h
  obtain ⟨Q,hq,hg,rfl⟩ := k
  refine ⟨P*Q,?_,?_,(eval_mul ..).symm⟩
  · intro j
    rw [coeff_mul]
    exact d.V.toSubring.sum_mem fun i _ => d.V.toSubring.mul_mem (hp _) (hq _)
  rw [show applyPoly (P*Q) = applyPoly P*applyPoly Q from funext fun _ => eval_mul ..]
  exact hf.product hg (applyPoly_limit _) (applyPoly_limit _)

theorem pow (h : Models d n f a) (r : ℕ) : Models d n (fun z => f z^r) (a^r) := by
  induction r with
  | zero => simp only [pow_zero]; exact one
  | succ r ih => simp only [pow_succ]; exact ih.mul h

theorem sum {I : Type*} {T : Finset I} {F : I → ℂ → ℂ} {v : I → ℂ}
    (h : ∀ i ∈ T, Models d n (F i) (v i)) :
    Models d n (fun z => ∑ i ∈ T, F i z) (∑ i ∈ T, v i) := by
  classical
  induction T using Finset.induction with
  | empty => exact zero
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem compare (h : Models d n f a) (h' : Models d n g b) (he : f =ᶠ[cusp] g) : d.At n (a-b) := by
  refine (h.sub h').gain (.eq ?_)
  filter_upwards [he] with z hz
  simp [hz]

end Models
end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate.Disk

open Legendre Legendre.CM DiscPart ModularValuation
noncomputable section

variable {d : Disk} {n k : ℕ} {x y : ℂ}

theorem nonunit (h : d.At 1 x) : x ∈ d.V.nonunits := by
  rw [At,zpow_one] at h
  have hv := mul_nonunit d.V h (inv_small d.V d.pole)
  rwa [mul_right_comm,mul_inv_cancel₀ d.ne,one_mul] at hv

theorem unit_plus (h : d.At 1 (x-y)) (hn : y ≠ 0) (hy : y⁻¹ ∈ d.V) :
    x ≠ 0 ∧ x⁻¹ ∈ d.V := by
  have hi : x ∉ d.V.nonunits := by
    intro hx
    have hh := d.V.nonunits.sub_mem hx (nonunit h)
    rw [sub_sub_cancel,d.V.mem_nonunits_iff_or] at hh
    exact hh.elim hn (fun hv => hv hy)
  simpa only [d.V.mem_nonunits_iff_or,not_or,not_not] using hi

theorem unit_at_disc {β : ℂ} (hn : 2 ≤ n) (h : d.At n (β-part n d.t/d.t)) :
    β ≠ 0 ∧ (d.t*β)⁻¹ ∈ d.V := by
  have hu := part_unit d.V n d.pole
  have hi : d.At 1 (d.t*β - part n d.t) := by
    have hk := (d.gain (-1)).mul (h.mono (show (2:ℤ) ≤ n by omega))
    rw [neg_neg,zpow_one,mul_sub,mul_div_cancel₀ _ d.ne] at hk
    exact hk
  obtain ⟨hv,hh⟩ := unit_plus hi hu.2.1 hu.2.2
  exact ⟨right_ne_zero_of_mul hv,hh⟩

theorem frequency {β ν : ℂ} (hn : 2 ≤ n) (h : d.At n (β-part n d.t/d.t))
    (he : (2*ν)^12=β) : ν ≠ 0 ∧ d.At (-1) ν⁻¹ := by
  obtain ⟨hβ,hb⟩ := unit_at_disc hn h
  have hν : ν ≠ 0 := fun hn => hβ (by simpa [hn] using he.symm)
  refine ⟨hν,?_⟩
  rcases d.V.mem_or_inv_mem ν with hv|hv
  · rw [At,zpow_neg_one,show d.t⁻¹*ν⁻¹ = (d.t*β)⁻¹*4096*ν^11 by rw [←he];field_simp [d.ne];ring]
    exact d.V.toSubring.mul_mem (d.V.toSubring.mul_mem hb (natCast_mem d.V.toSubring 4096))
      (d.V.toSubring.pow_mem hv _)
  exact (d.at_of_mem hv).mono (by decide)

theorem clear {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ (d : Disk), d.t = t → ∀ {a m : ℕ}, 0 < a → a ≤ 2^m → d.At (-((C*m:ℕ):ℤ)) (a:ℂ)⁻¹ := by
  obtain ⟨C,hC,h⟩ := RatioLog.clear_local ht
  refine ⟨C,hC,fun d he a m ha hm => ?_⟩
  subst t
  rw [At,zpow_neg,zpow_natCast,←mul_inv]
  exact h d.V d.pole ha hm

end
end ZilberPink.Schneider.Tate.Disk
