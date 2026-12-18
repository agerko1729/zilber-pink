import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import ZilberPink.Residue

/-!
# Evaluation of varying polynomials at finite precision

For a fixed finite set of variables, subpower total degree and a
uniform moderate bound on the coefficients suffice to preserve
moderateness and negligible differences under evaluation.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {l : Filter ℕ} {u b : ℕ → ℕ} {g : ℝ} {x : ℕ → ℂ}
variable (hu : 0 ≤ g ∧ Tendsto u l atTop)

section Powers

include hu

theorem moderate_of_subpower (hb : Subpower l b u) :
    Moderate l u g (fun n => (b n : ℂ)) := by
  intro r hr
  filter_upwards [(subpower_iff_rpow hu.2).mp hb r (hu.1.trans_lt hr)] with n hn
  rw [Complex.norm_natCast]
  exact hn.trans (by linarith [Real.add_one_le_exp ((u n : ℝ) ^ r)])

theorem Moderate.pow (hx : Moderate l u g x) (k : ℕ) :
    Moderate l u g (fun n => x n ^ k) := by
  induction k with
  | zero => simpa using moderate_one l u g
  | succ k ih => simpa only [pow_succ] using ih.mul hu hx

theorem Moderate.pow_subpower (hx : Moderate l u g x) (hb : Subpower l b u) :
    Moderate l u g (fun n => x n ^ b n) := by
  intro s hs
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  filter_upwards [hx r hr, (subpower_iff_rpow hu.2).mp hb (s - r) (sub_pos.mpr hrs),
    hu.2.eventually (eventually_gt_atTop 0)] with n hxn hbn hn
  have hp : 0 < (u n : ℝ) := by exact_mod_cast hn
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) hxn (b n)).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    _ ≤ (u n : ℝ) ^ (s - r) * (u n : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right hbn (Real.rpow_nonneg hp.le r)
    _ = (u n : ℝ) ^ s := by rw [← Real.rpow_add hp, sub_add_cancel]

end Powers

section Norms

variable {I : Type*}

/-- A monomial of total degree at most `D` is determined by a tuple
of individual exponents in `0, ..., D`. -/
theorem support_card_bound [Fintype I] (f : MvPolynomial I ℂ) :
    f.support.card ≤ (f.totalDegree + 1) ^ Fintype.card I := by
  classical
  let code (e : f.support) (i : I) : Fin (f.totalDegree + 1) :=
    ⟨e.val i, Nat.lt_succ_of_le ((monomial_le_degreeOf i e.property).trans (degreeOf_le_totalDegree f i))⟩
  have hi : Function.Injective code := by
    intro e e' he
    exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun he i)))
  simpa using Fintype.card_le_of_injective code hi

private theorem product_bounds {R E : ℝ} {x y : I → ℂ} (he : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, 1 + ‖y i‖ ≤ R) (hd : ∀ i, ‖x i - y i‖ ≤ E)
    (a : I → ℕ) (s : Finset I) :
    ‖∏ i ∈ s, x i ^ a i‖ ≤ R ^ (∑ i ∈ s, a i) ∧
      ‖(∏ i ∈ s, x i ^ a i) - (∏ i ∈ s, y i ^ a i)‖ ≤ E * R ^ (∑ i ∈ s, a i) := by
  classical
  have step (i : I) (z w : ℂ) (V : ℝ) (hz : ‖z‖ ≤ V) (hw : ‖z - w‖ ≤ E * V) :
      ‖x i * z‖ ≤ R * V ∧ ‖x i * z - y i * w‖ ≤ E * (R * V) := by
    have hR := (norm_nonneg _).trans (hx i)
    have hV := (norm_nonneg _).trans hz
    refine ⟨(norm_mul_le _ _).trans (mul_le_mul (hx i) hz (norm_nonneg _) hR), ?_⟩
    calc
      _ = ‖(x i - y i) * z + y i * (z - w)‖ := by congr 1; ring
      _ ≤ ‖(x i - y i) * z‖ + ‖y i * (z - w)‖ := norm_add_le _ _
      _ ≤ E * V + ‖y i‖ * (E * V) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (hd i) hz (norm_nonneg _) he)
          (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ = E * ((1 + ‖y i‖) * V) := by ring
      _ ≤ E * (R * V) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hy i) hV) he
  have powers (i : I) (z w : ℂ) (V : ℝ) (hz : ‖z‖ ≤ V) (hw : ‖z - w‖ ≤ E * V) (k : ℕ) :
      ‖x i ^ k * z‖ ≤ R ^ k * V ∧ ‖x i ^ k * z - y i ^ k * w‖ ≤ E * (R ^ k * V) := by
    induction k with
    | zero => simpa using And.intro hz hw
    | succ k ih => simpa only [pow_succ', mul_assoc] using step i _ _ _ ih.1 ih.2
  induction s using Finset.induction_on with
  | empty => simp [he]
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi, pow_add] using powers i _ _ _ ih.1 ih.2 (a i)

/-- A common bound for evaluation and for the amplification of
a uniform coordinate error. -/
theorem polynomial_eval_bounds [Fintype I] (f : MvPolynomial I ℂ) {R E C : ℝ} {x y : I → ℂ}
    (hr : 1 ≤ R) (he : 0 ≤ E) (hc : 0 ≤ C) (hf : ∀ e, ‖f.coeff e‖ ≤ C)
    (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, 1 + ‖y i‖ ≤ R) (hd : ∀ i, ‖x i - y i‖ ≤ E) :
    let V := ((f.totalDegree : ℝ) + 1) ^ Fintype.card I * (C * R ^ f.totalDegree)
    ‖eval x f‖ ≤ V ∧ ‖eval x f - eval y f‖ ≤ E * V := by
  let m (x : I → ℂ) (e : I →₀ ℕ) := ∏ i ∈ e.support, x i ^ e i
  have hm (e : I →₀ ℕ) (h : e ∈ f.support) :
      ‖m x e‖ ≤ R ^ f.totalDegree ∧ ‖m x e - m y e‖ ≤ E * R ^ f.totalDegree := by
    obtain ⟨h₁, h₂⟩ := product_bounds he hx hy hd e e.support
    have hpow : R ^ (∑ i ∈ e.support, e i) ≤ R ^ f.totalDegree := pow_le_pow_right₀ hr (le_totalDegree h)
    exact ⟨h₁.trans hpow, h₂.trans (mul_le_mul_of_nonneg_left hpow he)⟩
  have hs (w : (I →₀ ℕ) → ℂ) (V : ℝ) (hv : 0 ≤ V) (hw : ∀ e ∈ f.support, ‖w e‖ ≤ V) :
      ‖∑ e ∈ f.support, f.coeff e * w e‖ ≤ ((f.totalDegree : ℝ) + 1) ^ Fintype.card I * (C * V) := by
    calc
      _ ≤ ∑ e ∈ f.support, C * V := norm_sum_le_of_le _ fun e he =>
        (norm_mul_le _ _).trans (mul_le_mul (hf e) (hw e he) (norm_nonneg _) hc)
      _ = (f.support.card : ℝ) * (C * V) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast support_card_bound f) (mul_nonneg hc hv)
  constructor
  · exact hs (m x) (R ^ f.totalDegree) (by positivity) (fun e he => (hm e he).1)
  · rw [eval_eq, eval_eq, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    have h := hs (fun e => m x e - m y e) (E * R ^ f.totalDegree) (by positivity) (fun e he => (hm e he).2)
    exact h.trans_eq (by ring)

end Norms

theorem Moderate.norm (hx : Moderate l u g x) : Moderate l u g (fun n => (‖x n‖ : ℂ)) :=
  hx.of_norm_le (Eventually.of_forall (fun _ => by simp))

theorem Negligible.norm (hx : Negligible l u g x) : Negligible l u g (fun n => (‖x n‖ : ℂ)) :=
  hx.of_norm_le (Eventually.of_forall (fun _ => by simp))

/-- A uniform moderate bound on the coefficients is equivalent to
moderateness of a single scalar majorant. -/
theorem moderate_coefficients_iff {I : Type*} {f : ℕ → MvPolynomial I ℂ} :
    (∀ r : ℝ, g < r → ∀ᶠ n in l, ∀ e, ‖(f n).coeff e‖ ≤ Real.exp ((u n : ℝ) ^ r)) ↔
      ∃ c : ℕ → ℂ, Moderate l u g c ∧ ∀ᶠ n in l, ∀ e, ‖(f n).coeff e‖ ≤ ‖c n‖ := by
  constructor
  · intro h
    classical
    have hm (n : ℕ) : ∃ j, ∀ e, ‖(f n).coeff e‖ ≤ ‖(f n).coeff j‖ := by
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image (insert 0 (f n).support)
        (fun e => ‖(f n).coeff e‖) ⟨0, Finset.mem_insert_self ..⟩
      refine ⟨j, fun e => ?_⟩
      by_cases he : e ∈ (f n).support
      · exact hj e (Finset.mem_insert_of_mem he)
      · rw [notMem_support_iff.mp he, norm_zero]
        exact norm_nonneg _
    choose j hj using hm
    exact ⟨fun n => (f n).coeff (j n), fun r hr => (h r hr).mono (fun n hn => hn (j n)),
      Eventually.of_forall hj⟩
  · rintro ⟨c, hc, hcoeff⟩ r hr
    filter_upwards [hc r hr, hcoeff] with n hn hb e
    exact (hb e).trans hn

section Evaluation

variable {I : Type*} [Fintype I] {f : ℕ → MvPolynomial I ℂ} {c : ℕ → ℂ} {z w : ℕ → I → ℂ}

include hu

/-- Low total degree, an eventual uniform coefficient bound by a
moderate sequence and negligible coordinate differences suffice.
All polynomials can vary with the index. -/
theorem eval_low_polynomial
    (hd : Subpower l (fun n => (f n).totalDegree) u) (hc : Moderate l u g c)
    (hcoeff : ∀ᶠ n in l, ∀ e, ‖(f n).coeff e‖ ≤ ‖c n‖)
    (hz : ∀ i, Moderate l u g (fun n => z n i))
    (hdiff : ∀ i, Negligible l u g (fun n => z n i - w n i)) :
    Moderate l u g (fun n => eval (z n) (f n)) ∧
      Negligible l u g (fun n => eval (z n) (f n) - eval (w n) (f n)) := by
  have hw (i : I) : Moderate l u g (fun n => w n i) := by
    simpa only [sub_sub_cancel] using (hz i).sub hu (hdiff i).moderate
  let R (n : ℕ) := 1 + ∑ i, (‖z n i‖ + ‖w n i‖)
  let E (n : ℕ) := ∑ i, ‖z n i - w n i‖
  let V (n : ℕ) := (((f n).totalDegree : ℝ) + 1) ^ Fintype.card I * (‖c n‖ * R n ^ (f n).totalDegree)
  have hr (n : ℕ) : 1 ≤ R n := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))
  have he (n : ℕ) : 0 ≤ E n := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hv (n : ℕ) : 0 ≤ V n := by
    have hr' := hr n
    unfold V
    positivity
  have hR : Moderate l u g (fun n => (R n : ℂ)) := by
    simp only [R, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
    exact (moderate_one l u g).add hu (Moderate.sum hu Finset.univ (fun i _ => (hz i).norm.add hu (hw i).norm))
  have hE : Negligible l u g (fun n => (E n : ℂ)) := by
    simp only [E, Complex.ofReal_sum]
    exact Negligible.sum hu Finset.univ (fun i _ => (hdiff i).norm)
  have hV : Moderate l u g (fun n => (V n : ℂ)) := by
    simp only [V, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_one]
    exact (((moderate_of_subpower hu hd).add hu (moderate_one l u g)).pow hu (Fintype.card I)).mul hu
      (hc.norm.mul hu (hR.pow_subpower hu hd))
  have hb : ∀ᶠ n in l, ‖eval (z n) (f n)‖ ≤ V n ∧
      ‖eval (z n) (f n) - eval (w n) (f n)‖ ≤ E n * V n := by
    filter_upwards [hcoeff] with n hn
    have hsum (i : I) : ‖z n i‖ + ‖w n i‖ ≤ ∑ j, (‖z n j‖ + ‖w n j‖) :=
      Finset.single_le_sum (f := fun j => ‖z n j‖ + ‖w n j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
    apply polynomial_eval_bounds (f n) (hr n) (he n) (norm_nonneg _) hn
    · intro i
      unfold R
      linarith [hsum i, norm_nonneg (w n i)]
    · intro i
      unfold R
      linarith [hsum i, norm_nonneg (z n i)]
    · intro i
      exact Finset.single_le_sum (f := fun j => ‖z n j - w n j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  constructor
  · apply hV.of_norm_le
    filter_upwards [hb] with n hn
    rw [Complex.norm_of_nonneg (hv n)]
    exact hn.1
  · apply (hE.mul_moderate hu hV).of_norm_le
    filter_upwards [hb] with n hn
    rw [norm_mul, Complex.norm_of_nonneg (he n), Complex.norm_of_nonneg (hv n)]
    exact hn.2

theorem moderate_eval
    (hd : Subpower l (fun n => (f n).totalDegree) u) (hc : Moderate l u g c)
    (hcoeff : ∀ᶠ n in l, ∀ e, ‖(f n).coeff e‖ ≤ ‖c n‖)
    (hz : ∀ i, Moderate l u g (fun n => z n i)) : Moderate l u g (fun n => eval (z n) (f n)) := by
  have he (i : I) : Negligible l u g (fun n => z n i - z n i) := by
    simpa using negligible_zero l u g
  exact (eval_low_polynomial hu hd hc hcoeff hz he).1

end Evaluation

end ZilberPink.Precision
