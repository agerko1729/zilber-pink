import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import ZilberPink.RatioLogCusp
import ZilberPink.SchneiderInvariants

/-!
# The Jacobi series in the multiplicative coordinate

The d-th moment is the d-th Euler derivative in Z. Shifting
mathlib's theta function by a half-period gives the normalization
with the triangular exponents j(j−1)/2.
-/

namespace ZilberPink.Schneider.Tate

open RatioLog UpperHalfPlane Filter
open scoped Topology
noncomputable section

def index (j : ℤ) : ℕ := (j*(j-1)/2).toNat
def term (d : ℕ) (q Z : ℂ) (j : ℤ) := (j:ℂ)^d * q^(index j) * (-Z)^j
def theta (d : ℕ) (q Z : ℂ) := ∑' j : ℤ, term d q Z j

theorem twice_index (j : ℤ) : 2*(index j:ℤ) = j*(j-1) := by
  have h : 0 ≤ j*(j-1) := by
    by_cases h : 0 < j
    · exact mul_nonneg h.le (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  obtain ⟨n,hn⟩ := j.even_mul_pred_self
  unfold index
  omega

def E (z : ℂ) := Complex.exp (turn*z)

theorem E_half : E (1/2) = -1 := by
  unfold E turn
  rw [show 2*(Real.pi:ℂ)*Complex.I*(1/2) = Real.pi*Complex.I by ring,Complex.exp_pi_mul_I]

theorem E_add (z w : ℂ) : E (z+w) = E z * E w := by rw [E,mul_add,Complex.exp_add];rfl

def shift (τ x : ℂ) := x+1/2-τ/2

theorem term_eq (d : ℕ) (τ x : ℂ) (j : ℤ) :
    term d (E τ) (E x) j = (j:ℂ)^d * jacobiTheta₂_term j (shift τ x) τ := by
  have he : (2:ℂ)*(index j:ℂ) = (j:ℂ)*(j-1) := by exact_mod_cast twice_index j
  have hn : -E x = E (x+1/2) := by rw [E_add,E_half,mul_neg_one]
  rw [term,hn,mul_assoc,E,E,←Complex.exp_nat_mul,←Complex.exp_int_mul,←Complex.exp_add,jacobiTheta₂_term]
  congr 2
  unfold turn shift
  linear_combination (Real.pi:ℂ)*Complex.I*τ * he

private def moment (d : ℕ) (τ z : ℂ) (j : ℤ) := (j:ℂ)^d * jacobiTheta₂_term j z τ

private theorem moment_bound (d : ℕ) {S : ℝ} {τ z : ℂ} (ht : 0 < τ.im) (hz : |z.im| ≤ S) (j : ℤ) :
    ‖moment d τ z j‖ ≤ (|j|^d:ℝ)*Real.exp (-Real.pi*(τ.im*j^2-2*S*|j|)) := by
  rw [moment,norm_mul,norm_pow,Complex.norm_intCast,←Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (norm_jacobiTheta₂_term_le ht hz le_rfl j) (by positivity)

private theorem sum_moment (d : ℕ) {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) : Summable (moment d τ z) :=
  (summable_pow_mul_jacobiTheta₂_term_bound |z.im| ht d).of_norm_bounded (moment_bound d ht le_rfl)

theorem sum_term (d : ℕ) {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) : Summable (term d (E τ) (E z)) := by
  rw [show term d (E τ) (E z) = moment d τ (shift τ z) from funext (term_eq d τ z)]
  exact sum_moment d ht _

private theorem moment_deriv (d : ℕ) {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) :
    HasDerivAt (fun z => ∑' j, moment d τ z j) (turn * ∑' j, moment (d+1) τ z j) z := by
  let S := |z.im|+1
  let V := {y : ℂ | |y.im| < S}
  have hz : z ∈ V := lt_add_one |z.im|
  have ho : IsOpen V := Complex.continuous_im.abs.isOpen_preimage _ isOpen_Iio
  have hp : IsPreconnected V := by
    refine Convex.isPreconnected ?_
    simpa only [V,abs_lt] using (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  let g := fun j y => moment d τ y j
  let g' := fun j y => turn*moment (d+1) τ y j
  have hg (j : ℤ) (y : ℂ) (_ : y ∈ V) : HasDerivAt (g j) (g' j y) y := by
    have h := ((((hasDerivAt_id' y).const_mul (turn*(j:ℂ))).add_const
      ((Real.pi:ℂ)*Complex.I*(j:ℂ)^2*τ)).cexp).const_mul ((j:ℂ)^d)
    exact h.congr_deriv (by unfold g' moment jacobiTheta₂_term turn;rw [pow_succ];ring)
  let u := fun j : ℤ => ‖turn‖*((|j|^(d+1):ℝ)*Real.exp (-Real.pi*(τ.im*j^2-2*S*|j|)))
  have hu : Summable u := (summable_pow_mul_jacobiTheta₂_term_bound S ht (d+1)).mul_left _
  have hh (j : ℤ) (y : ℂ) (hy : y ∈ V) : ‖g' j y‖ ≤ u j := by
    unfold g' u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (moment_bound _ ht hy.le j) (norm_nonneg _)
  rw [←tsum_mul_left]
  exact hasDerivAt_tsum_of_isPreconnected hu ho hp hg hh hz (sum_moment d ht z) hz

def F (τ : ℂ) (d : ℕ) (x : ℂ) := theta d (E τ) (E x)

theorem F_deriv {τ : ℂ} (ht : 0 < τ.im) (d : ℕ) (x : ℂ) :
    HasDerivAt (F τ d) (turn*F τ (d+1) x) x := by
  have h (d : ℕ) : F τ d = fun x => ∑' j, moment d τ (shift τ x) j := by
    funext y
    exact tsum_congr (term_eq d τ y)
  rw [h,h]
  have he := (moment_deriv d ht (shift τ x)).comp x
    (((hasDerivAt_id' x).add_const (1/2)).sub_const (τ/2))
  exact he.congr_deriv (by simp)

theorem F_analytic {τ : ℂ} (ht : 0 < τ.im) (d : ℕ) (x : ℂ) : AnalyticAt ℂ (F τ d) x :=
  (show Differentiable ℂ (F τ d) from fun z => (F_deriv ht d z).differentiableAt).analyticAt x

theorem E_offset (s : ℂ) : E (1/2+s/turn) = -Complex.exp s := by
  rw [E_add,E_half,E,mul_div_cancel₀ _ turn_ne,neg_one_mul]

theorem theta_deriv {τ : ℂ} (ht : 0 < τ.im) (d : ℕ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => theta d (E τ) (-(Complex.exp s))) (theta (d+1) (E τ) (-(Complex.exp t))) t := by
  have he := (F_deriv ht d (1/2+t/turn)).comp t (((hasDerivAt_id' t).div_const turn).const_add (1/2))
  simp only [Function.comp_def,F,E_offset] at he
  exact he.congr_deriv (by field_simp [turn_ne])

end
end ZilberPink.Schneider.Tate

/-!
# Isolating the simple theta zero in a central annulus

Pair the indices −n and n+1. Their sum is divisible by 1−Z.
On the annulus the remaining factor is within 3/7 of one.
-/

namespace ZilberPink.Schneider.Tate

noncomputable section

private def pair (d : ℕ) (q Z : ℂ) (n : ℕ) :=
  term d q Z (-(n:ℤ)) + term d q Z (n+1)

private theorem sum_pair {d : ℕ} {q Z : ℂ} (h : Summable (term d q Z)) :
    HasSum (pair d q Z) (theta d q Z) := by
  have hh := ((Equiv.neg ℤ).hasSum_iff.mpr h.hasSum).nat_add_neg_add_one
  simpa only [Function.comp_def,Equiv.neg_apply,neg_neg,pair,theta] using hh

private theorem index_pair (n : ℕ) : index ((n:ℤ)+1) = index (-(n:ℤ)) := by
  unfold index
  rw [show ((n:ℤ)+1)*((n:ℤ)+1-1) = -(n:ℤ)*(-(n:ℤ)-1) by ring]

private theorem index_ge (n : ℕ) : n ≤ index (-(n:ℤ)) := by
  have h := twice_index (-(n:ℤ))
  suffices (n:ℤ) ≤ (index (-(n:ℤ)):ℤ) by exact_mod_cast this
  rcases n with _ | n
  · positivity
  push_cast at h ⊢
  nlinarith only [h,Int.natCast_nonneg n,sq_nonneg (n:ℤ)]

def component (q Z : ℂ) (n : ℕ) :=
  q^index (-(n:ℤ)) * (-Z)^(-(n:ℤ)) * ∑ j ∈ Finset.range (2*n+1), Z^j

private theorem odd (Z : ℂ) (n : ℕ) : (-Z)^(2*n+1) = -Z^(2*n+1) := by
  rw [pow_succ,pow_succ,pow_mul,pow_mul,neg_sq,mul_neg]

private theorem upper_pair {Z : ℂ} (hZ : Z ≠ 0) (n : ℕ) :
    (-Z)^((n:ℤ)+1) = (-Z)^(-(n:ℤ)) * (-Z^(2*n+1)) := by
  rw [←odd,←zpow_natCast,←zpow_add₀ (neg_ne_zero.mpr hZ)]
  congr 1
  push_cast
  ring

private theorem pair_zero (q : ℂ) {Z : ℂ} (hZ : Z ≠ 0) (n : ℕ) :
    pair 0 q Z n = component q Z n * (1-Z) := by
  rw [component,mul_assoc,geom_sum_mul_neg,pair,term,term,index_pair,upper_pair hZ]
  simp only [pow_zero,one_mul]
  ring

private theorem pair_one (q : ℂ) (n : ℕ) : pair 1 q 1 n = -component q 1 n := by
  rw [component,pair,term,term,index_pair,upper_pair one_ne_zero]
  simp only [one_pow,pow_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  push_cast
  ring

private theorem count_le (n : ℕ) : (2:ℝ)*n+1 ≤ 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem geom_bound (Z : ℂ) (n : ℕ) :
    ‖∑ j ∈ Finset.range (2*n+1), Z^j‖ ≤ 3^n*(max 1 ‖Z‖)^(2*n) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (2*n+1), ‖Z^j‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ Finset.range (2*n+1), (max 1 ‖Z‖)^(2*n) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left ..) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (count_le n) (by positivity)

private theorem component_bound {q Z : ℂ} (hq : ‖q‖ ≤ 1) (hZ : Z ≠ 0)
    (hl : ‖q‖/‖Z‖ ≤ 1/10) (hr : ‖q‖*‖Z‖ ≤ 1/10) (n : ℕ) :
    ‖component q Z n‖ ≤ (3/10:ℝ)^n := by
  have hp : ‖q‖/‖Z‖ * (max 1 ‖Z‖)^2 ≤ 1/10 := by
    rcases le_total ‖Z‖ 1 with h | h
    · simpa [max_eq_left h] using hl
    rw [max_eq_right h,pow_two,←mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hZ)]
    exact hr
  rw [component,norm_mul,norm_mul,norm_pow,zpow_neg,zpow_natCast,norm_inv,norm_pow,norm_neg]
  calc
    _ ≤ ‖q‖^n*(‖Z‖^n)⁻¹ * (3^n*(max 1 ‖Z‖)^(2*n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hq (index_ge n))
        (by positivity)) (geom_bound Z n) (norm_nonneg _) (by positivity)
    _ = (3*(‖q‖/‖Z‖ * (max 1 ‖Z‖)^2))^n := by rw [pow_mul,mul_pow,mul_pow,div_pow];ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hp]) _

private theorem unit {q Z : ℂ} (hq : ‖q‖ ≤ 1) (hZ : Z ≠ 0)
    (hl : ‖q‖/‖Z‖ ≤ 1/10) (hr : ‖q‖*‖Z‖ ≤ 1/10) :
    Summable (component q Z) ∧ (∑' n, component q Z n) ≠ 0 := by
  have hb := component_bound hq hZ hl hr
  have hs := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(3/10:ℝ)‖ < 1)
  have h := hs.summable.of_norm_bounded hb
  refine ⟨h,fun hn => ?_⟩
  have ht := tsum_of_norm_bounded (hs.mul_right (3/10)) (f:=fun n => component q Z (n+1))
    (fun n => by rw [←pow_succ];exact hb _)
  have he := h.sum_add_tsum_nat_add 1
  rw [hn,Finset.sum_range_one,show component q Z 0 = 1 by simp [component,index]] at he
  rw [show (∑' n, component q Z (n+1)) = -1 by linear_combination he] at ht
  norm_num at ht

theorem annulus {q Z : ℂ} (hq : ‖q‖ ≤ 1) (hZ : Z ≠ 0)
    (hl : ‖q‖/‖Z‖ ≤ 1/10) (hr : ‖q‖*‖Z‖ ≤ 1/10) (hs : Summable (term 0 q Z)) :
    theta 0 q Z = 0 ↔ Z = 1 := by
  obtain ⟨ht,hn⟩ := unit hq hZ hl hr
  have h := sum_pair hs
  rw [show pair 0 q Z = (fun n => component q Z n*(1-Z)) from funext (pair_zero q hZ)] at h
  rw [h.unique (ht.hasSum.mul_right _),mul_eq_zero,or_iff_right hn,sub_eq_zero,eq_comm]

theorem simple {q : ℂ} (hq : ‖q‖ ≤ 1/100) (hs : Summable (term 1 q 1)) :
    theta 1 q 1 ≠ 0 := by
  have hi : ‖q‖ ≤ 1/10 := hq.trans (by norm_num)
  obtain ⟨ht,hn⟩ := unit (hq.trans (by norm_num)) one_ne_zero
    (by simpa using hi) (by simpa using hi)
  have h := sum_pair hs
  rw [show pair 1 q 1 = (fun n => - component q 1 n) from funext (pair_one q)] at h
  rw [h.unique ht.hasSum.neg]
  exact neg_ne_zero.mpr hn

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open RatioLog Function UpperHalfPlane
noncomputable section

theorem F_one (τ : ℂ) (d : ℕ) (z : ℂ) : F τ d (z+1) = F τ d z := by
  rw [F,E_add,show E 1 = 1 by rw [E,mul_one];exact Complex.exp_two_pi_mul_I,mul_one]
  rfl

private theorem jacobi (τ z : ℂ) : F τ 0 z = jacobiTheta₂ (shift τ z) τ := by
  unfold F theta jacobiTheta₂
  exact tsum_congr fun j => by rw [term_eq,pow_zero,one_mul]

def multiplier (z : ℂ) := Complex.exp (-(turn*z + (Real.pi:ℂ)*Complex.I))

theorem F_shift (τ z : ℂ) : F τ 0 (z+τ) = multiplier z * F τ 0 z := by
  rw [jacobi,jacobi,show shift τ (z+τ) = shift τ z+τ by unfold shift;ring,jacobiTheta₂_add_left']
  unfold multiplier shift turn
  congr 2
  ring

private theorem multiplier_deriv (z : ℂ) : HasDerivAt multiplier (-turn*multiplier z) z := by
  have h := ((((hasDerivAt_id' z).const_mul turn).add_const ((Real.pi:ℂ)*Complex.I)).neg).cexp
  exact h.congr_deriv (by simp only [multiplier,Pi.neg_apply];ring)

variable {τ : ℂ}

theorem F_shift₁ (ht : 0 < τ.im) (z : ℂ) :
    F τ 1 (z+τ) = multiplier z * (F τ 1 z - F τ 0 z) := by
  have h' := (F_deriv ht 0 (z+τ)).comp z ((hasDerivAt_id' z).add_const τ)
  have h := h'.unique
    (((multiplier_deriv z).mul (F_deriv ht 0 z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (F_shift τ)))
  apply mul_left_cancel₀ turn_ne
  linear_combination h

theorem F_shift₂ (ht : 0 < τ.im) (z : ℂ) :
    F τ 2 (z+τ) = multiplier z * (F τ 2 z - 2*F τ 1 z + F τ 0 z) := by
  have h' := (F_deriv ht 1 (z+τ)).comp z ((hasDerivAt_id' z).add_const τ)
  have h := h'.unique
    (((multiplier_deriv z).mul ((F_deriv ht 1 z).sub (F_deriv ht 0 z))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (F_shift₁ ht)))
  apply mul_left_cancel₀ turn_ne
  simp only [Pi.sub_apply] at h
  linear_combination h

theorem lattice_period {X : Type*} {f : ℂ → X} {τ : ℍ}
    (h : Periodic f 1) (h' : Periodic f (τ:ℂ)) {t : ℂ} (ht : t ∈ (normalizedPair τ).lattice) : Periodic f t := by
  obtain ⟨i,j,rfl⟩ := PeriodPair.mem_lattice.mp ht
  exact (h.int_mul i).add_period (h'.int_mul j)

private theorem norm_E (x : ℂ) : ‖E x‖ = Real.exp (-2*Real.pi*x.im) := by
  rw [E,Complex.norm_exp]
  congr 1
  simp [turn,Complex.mul_re,Complex.mul_im]

private theorem strip_zero {τ z : ℂ} (hτ : 0 < τ.im) (hq : ‖E τ‖ ≤ 1/100)
    (hz : |z.im| ≤ τ.im/2) : F τ 0 z = 0 ↔ E z = 1 := by
  have h : Real.exp (-Real.pi*τ.im) ≤ 1/10 := by
    rw [norm_E,show -2*Real.pi*τ.im = -Real.pi*τ.im + -Real.pi*τ.im by ring,Real.exp_add] at hq
    nlinarith only [hq]
  have hp := Real.pi_pos.le
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  refine annulus (hq.trans (by norm_num)) (Complex.exp_ne_zero _) ?_ ?_ (sum_term 0 hτ z)
  · rw [norm_E,norm_E,←Real.exp_sub]
    refine le_trans ?_ h
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hr hp]
  rw [norm_E,norm_E,←Real.exp_add]
  refine le_trans ?_ h
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl hp]

theorem F_zero {τ : ℍ} (hq : ‖E τ‖ ≤ 1/100) (x : ℂ) :
    F τ 0 x = 0 ↔ x ∈ (normalizedPair τ).lattice := by
  let f := fun z => F τ 0 z = 0
  have h₁ : Periodic f 1 := by intro z;unfold f;rw [F_one]
  have h₂ : Periodic f (τ:ℂ) := by
    intro z
    simp only [f,F_shift,mul_eq_zero,multiplier,Complex.exp_ne_zero,false_or]
  have hτ : 0 < (τ:ℂ).im := τ.im_pos
  constructor
  · intro he
    let n := round (x.im/(τ:ℂ).im)
    let y := x-n*(τ:ℂ)
    have hy : |y.im| ≤ (τ:ℂ).im/2 := by
      have hh := mul_le_mul_of_nonneg_right (abs_sub_round (x.im/(τ:ℂ).im)) hτ.le
      have ht : |x.im/(τ:ℂ).im-(n:ℝ)| * (τ:ℂ).im = |y.im| := by
        rw [show y.im = (x.im/(τ:ℂ).im-(n:ℝ)) * (τ:ℂ).im by
          simp only [y,Complex.sub_im,Complex.mul_im,Complex.intCast_im,Complex.intCast_re,zero_mul,
            add_zero,sub_mul,div_mul_cancel₀ _ hτ.ne'],abs_mul,abs_of_pos hτ]
      rw [ht] at hh
      linarith only [hh]
    have hf : f y := by rwa [show f y = f x from (h₂.int_mul n).sub_eq x]
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp ((strip_zero hτ hq hy).mp hf)
    have hm' : y = m := mul_left_cancel₀ turn_ne (hm.trans (mul_comm ..))
    refine PeriodPair.mem_lattice.mpr ⟨m,n,?_⟩
    change (m:ℂ)*1+n*(τ:ℂ) = x
    rw [mul_one,←hm']
    exact sub_add_cancel ..
  intro hx
  have h := lattice_period h₁ h₂ hx 0
  rw [zero_add] at h
  change f x
  rw [h]
  exact (strip_zero hτ hq (by simp only [Complex.zero_im,abs_zero];positivity)).mpr (by simp [E])

end
end ZilberPink.Schneider.Tate

/-!
# The Laurent term at the theta zero

The pole in the negative logarithmic second derivative agrees
with that of the Weierstrass function. Three derivatives at the
origin determine the remaining constant.
-/

namespace ZilberPink.Schneider.Tate

open RatioLog UpperHalfPlane Filter
open scoped Topology
noncomputable section

variable {τ : ℍ}

private def G (τ : ℍ) := dslope (F τ 0) 0

private theorem G_analytic (τ : ℍ) (x : ℂ) : AnalyticAt ℂ (G τ) x := by
  have h := (Complex.differentiableOn_dslope (f:=F τ 0)
    (show Set.univ ∈ 𝓝 (0:ℂ) from univ_mem)).mpr
    (fun y _ => (F_deriv τ.im_pos 0 y).differentiableAt.differentiableWithinAt)
  exact h.analyticAt univ_mem

variable (hq : ‖E τ‖ ≤ 1/100)
include hq

theorem first_nonzero : F τ 1 0 ≠ 0 := by
  have hs := sum_term 1 τ.im_pos 0
  rw [F,show E 0 = 1 by simp [E]]
  exact simple hq (by simpa only [show E 0 = 1 by simp [E]] using hs)

private theorem G_eq (z : ℂ) : F τ 0 z = z*G τ z := by
  have h := (F_zero hq 0).mpr (normalizedPair τ).lattice.zero_mem
  simpa only [G,h,sub_zero,smul_eq_mul] using (sub_smul_dslope (F τ 0) 0 z).symm

private theorem G₁ (z : ℂ) : turn*F τ 1 z = G τ z + z*deriv (G τ) z := by
  have h := (F_deriv τ.im_pos 0 z).unique
    (((hasDerivAt_id' z).mul (G_analytic τ z).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall (G_eq hq)))
  linear_combination h

private theorem G₂ (z : ℂ) :
    turn^2*F τ 2 z = 2*deriv (G τ) z + z*deriv (deriv (G τ)) z := by
  have hf := G_analytic τ z
  have h := ((F_deriv τ.im_pos 1 z).const_mul turn).unique
    ((hf.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' z).mul hf.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall (G₁ hq)))
  linear_combination h

private theorem G₃ : turn^3*F τ 3 0 = 3*deriv (deriv (G τ)) 0 := by
  have hf := (G_analytic τ 0).deriv
  have h := ((F_deriv τ.im_pos 2 0).const_mul (turn^2)).unique
    (((hf.differentiableAt.hasDerivAt.const_mul 2).add
      ((hasDerivAt_id' 0).mul hf.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall (G₂ hq)))
  linear_combination h

private theorem G_ne : G τ 0 ≠ 0 := by
  have h := G₁ hq 0
  rw [zero_mul,add_zero] at h
  exact h ▸ mul_ne_zero turn_ne (first_nonzero hq)

def correction (τ : ℍ) :=
  F τ 3 0/(3*F τ 1 0) - (F τ 2 0/(2*F τ 1 0))^2

def logarithmic (τ : ℍ) (z : ℂ) := (F τ 1 z/F τ 0 z)^2 - F τ 2 z/F τ 0 z

def difference (τ : ℍ) (z : ℂ) :=
  if F τ 0 z = 0 then correction τ else (normalizedPair τ).weierstrassP z / turn^2 - logarithmic τ z

private def localPart (τ : ℍ) (z : ℂ) :=
  ((normalizedPair τ).weierstrassPExcept 0 z + deriv (deriv (G τ)) z / G τ z -
    (deriv (G τ) z / G τ z)^2) / turn^2

private theorem localPart_zero : localPart τ 0 = correction τ := by
  have h₁ := G₁ hq 0
  have h₂ := G₂ hq 0
  have h₃ := G₃ hq
  rw [zero_mul,add_zero] at h₁ h₂
  rw [localPart,correction,PeriodPair.weierstrassPExcept_zero,zero_add,
    ←h₁,show deriv (G τ) 0 = turn^2 * F τ 2 0 / 2 by linear_combination -h₂/2,
    show deriv (deriv (G τ)) 0 = turn^3 * F τ 3 0 / 3 by linear_combination -h₃/3]
  field_simp [turn_ne,first_nonzero hq]

private theorem localPart_eq {z : ℂ} (he : G τ z ≠ 0) : difference τ z = localPart τ z := by
  by_cases hz : z = 0
  · rw [hz,difference,if_pos ((F_zero hq 0).mpr (normalizedPair τ).lattice.zero_mem),localPart_zero hq]
  have hn : F τ 0 z ≠ 0 := by rw [G_eq hq];exact mul_ne_zero hz he
  let L := normalizedPair τ
  have hP : L.weierstrassP z = L.weierstrassPExcept 0 z + 1/z^2 := by
    simpa using (L.weierstrassPExcept_add 0 z).symm
  have h₁ : F τ 1 z = (G τ z+z*deriv (G τ) z)/turn := by
    rw [eq_div_iff turn_ne,mul_comm];exact G₁ hq z
  have h₂ : F τ 2 z = (2*deriv (G τ) z+z*deriv (deriv (G τ)) z)/turn^2 := by
    rw [eq_div_iff (pow_ne_zero _ turn_ne),mul_comm];exact G₂ hq z
  rw [difference,if_neg hn,logarithmic,localPart,G_eq hq,h₁,h₂,hP]
  field_simp [turn_ne]
  ring

theorem difference_regular : AnalyticAt ℂ (difference τ) 0 := by
  have hg := G_analytic τ 0
  have hn := G_ne hq
  have ha : AnalyticAt ℂ (localPart τ) 0 :=
    ((((normalizedPair τ).analyticAt_weierstrassPExcept 0).add (hg.deriv.deriv.div hg hn)).sub
      ((hg.deriv.div hg hn).pow 2)).div analyticAt_const (pow_ne_zero 2 turn_ne)
  exact ha.congr ((hg.continuousAt.eventually_ne hn).mono fun z hz => (localPart_eq hq hz).symm)

end
end ZilberPink.Schneider.Tate

/-!
# The Weierstrass coordinate as a quotient of Jacobi series

In the negative logarithmic second derivative the nonconstant
multipliers from translating the theta function cancel. The
difference from the Weierstrass function extends across the
period lattice. Double periodicity and Liouville's theorem
identify it with its value at zero.
-/

namespace ZilberPink.Schneider.Tate

open Function RatioLog UpperHalfPlane
noncomputable section

variable {τ : ℍ}

private theorem period_one (τ : ℍ) : Periodic (difference τ) 1 := by
  intro x
  have h := (normalizedPair τ).weierstrassP_add_coe x ⟨1,(normalizedPair τ).ω₁_mem_lattice⟩
  simp only [difference,logarithmic,F_one]
  rw [show (normalizedPair τ).weierstrassP (x+1) = _ from h]

private theorem period_tau (τ : ℍ) : Periodic (difference τ) (τ:ℂ) := by
  intro x
  have h := (normalizedPair τ).weierstrassP_add_coe x ⟨τ,(normalizedPair τ).ω₂_mem_lattice⟩
  have hm : multiplier x ≠ 0 := Complex.exp_ne_zero _
  unfold difference
  rw [F_shift]
  by_cases hz : F τ 0 x = 0
  · simp [hz]
  rw [if_neg (mul_ne_zero hm hz),if_neg hz,show (normalizedPair τ).weierstrassP (x+τ) = _ from h]
  congr 1
  rw [logarithmic,logarithmic,F_shift₁ τ.im_pos,F_shift₂ τ.im_pos,F_shift,
    mul_div_mul_left _ _ hm,mul_div_mul_left _ _ hm]
  field_simp
  ring

private theorem periodic (τ : ℍ) {y : ℂ} (hy : y ∈ (normalizedPair τ).lattice) :
    Periodic (difference τ) y :=
  lattice_period (period_one τ) (period_tau τ) hy

private theorem analytic (hq : ‖E τ‖ ≤ 1/100) (x : ℂ) : AnalyticAt ℂ (difference τ) x := by
  by_cases hx : x ∈ (normalizedPair τ).lattice
  · have h := (difference_regular hq).comp_of_eq
      (show AnalyticAt ℂ (fun y : ℂ => y-x) x from analyticAt_id.sub analyticAt_const) (sub_self x)
    exact h.congr (Filter.Eventually.of_forall ((periodic τ hx).sub_eq))
  have hn := mt (F_zero hq x).mp hx
  have hf := F_analytic τ.im_pos
  have h : AnalyticAt ℂ (fun y => (normalizedPair τ).weierstrassP y / turn^2 - logarithmic τ y) x :=
    (((normalizedPair τ).analyticOnNhd_weierstrassP x hx).div analyticAt_const (pow_ne_zero _ turn_ne)).sub
      ((((hf 1 x).div (hf 0 x) hn).pow 2).sub ((hf 2 x).div (hf 0 x) hn))
  exact h.congr (((hf 0 x).continuousAt.eventually_ne hn).mono fun _ hy => (if_neg hy).symm)

theorem weierstrass (τ : ℍ) (hq : ‖E τ‖ ≤ 1/100) (x : ℂ)
    (hx : x ∉ (normalizedPair τ).lattice) :
    theta 1 (E τ) 1 ≠ 0 ∧ theta 0 (E τ) (E x) ≠ 0 ∧
    (normalizedPair τ).weierstrassP x / turn^2 =
      (theta 1 (E τ) (E x) / theta 0 (E τ) (E x))^2 -
      theta 2 (E τ) (E x) / theta 0 (E τ) (E x) +
      theta 3 (E τ) 1 / (3*theta 1 (E τ) 1) -
      (theta 2 (E τ) 1 / (2*theta 1 (E τ) 1))^2 := by
  have hF : Differentiable ℂ (difference τ) := fun y => (analytic hq y).differentiableAt
  have hK := IsZLattice.isCompact_range_of_periodic (normalizedPair τ).lattice (difference τ)
    hF.continuous (fun y z hz => periodic τ hz y)
  obtain ⟨c,hc⟩ := hF.exists_const_forall_eq_of_bounded hK.isBounded
  have he := (hc x).trans (hc 0).symm
  have h₀ := (F_zero hq 0).mpr (normalizedPair τ).lattice.zero_mem
  have hn := mt (F_zero hq x).mp hx
  have h := first_nonzero hq
  rw [difference,if_neg hn,difference,if_pos h₀,logarithmic,correction] at he
  simp only [F,show E 0 = 1 by simp [E]] at h he
  exact ⟨h,hn,by linear_combination he⟩

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Filter
open scoped Topology
noncomputable section

def window (N : ℕ) := Finset.Icc (-(N:ℤ)) ((N:ℤ)+1)
def trunc (d N : ℕ) (q Z : ℂ) := ∑ j ∈ window N, term d q Z j

theorem index_large {N : ℕ} {j : ℤ} (hj : j ∉ window N) : N ≤ index j := by
  rw [window,Finset.mem_Icc,not_and_or] at hj
  have h := twice_index j
  have hp : 0 ≤ (N:ℤ) := by positivity
  suffices (N:ℤ) ≤ index j by exact_mod_cast this
  rcases hj with hj | hj
  · have he : j+1 ≤ -(N:ℤ) := by omega
    nlinarith only [h,hp,he,sq_nonneg (j+1)]
  have he : (N:ℤ)+2 ≤ j := by omega
  nlinarith only [h,hp,he,sq_nonneg (j-2)]

private theorem term_norm (d : ℕ) (q : ℂ) {Z : ℂ} (hZ : ‖Z‖ = 1) (j : ℤ) :
    ‖term d q Z j‖ = ‖(j:ℂ)‖^d * ‖q‖^index j := by
  rw [term,norm_mul,norm_mul,norm_pow,norm_pow,norm_zpow,norm_neg,hZ,one_zpow,mul_one]

theorem theta_tail (d N : ℕ) :
    ∃ C : ℝ, ∀ᶠ q : ℂ in 𝓝 0, ∀ Z : ℂ, ‖Z‖ = 1 →
      ‖theta d q Z - trunc d N q Z‖ ≤ C*‖q‖^N := by
  let r := E Complex.I
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  let S : Set ℤ := (window N : Set ℤ)ᶜ
  let u := fun j : ℤ => ‖term d r 1 j‖
  have hu : Summable u := by
    have h := (sum_term d (τ:=Complex.I) (by simp) 0).norm
    simpa only [E,mul_zero,Complex.exp_zero,r,u] using h
  refine ⟨(∑' j : S, u j)/‖r‖^N,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with q hq Z hZ
  have hq' : ‖q‖ ≤ ‖r‖ := (by simpa only [Metric.mem_ball,dist_zero_right] using hq : ‖q‖ < ‖r‖).le
  have ht : Summable (term d q Z) := hu.of_norm_bounded (by
    intro j
    simp only [u,term_norm _ _ hZ,term_norm _ _ norm_one]
    gcongr)
  have he : theta d q Z - trunc d N q Z = ∑' j : S, term d q Z j :=
    (eq_sub_iff_add_eq'.mpr (ht.sum_add_tsum_compl (s:=window N))).symm
  rw [he,show (∑' j : S, u j)/‖r‖^N*‖q‖^N = (‖q‖/‖r‖)^N*(∑' j : S, u j) by rw [div_pow];ring]
  refine tsum_of_norm_bounded ((hu.subtype S).hasSum.mul_left _) fun j => ?_
  simp only [u,Function.comp_apply,term_norm _ _ hZ,term_norm _ _ norm_one]
  have h := pow_le_pow_of_le_one (div_nonneg (norm_nonneg _) hr.le)
    ((div_le_one hr).mpr hq') (index_large j.prop)
  rw [div_pow,div_le_iff₀ (pow_pos hr _)] at h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end ZilberPink.Schneider.Tate
