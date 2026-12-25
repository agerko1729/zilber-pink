import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Gauss bounds on coefficients of formal series

Use boundedness of the weighted coefficients at a positive radius.
To estimate products, first work at a smaller radius.
-/

namespace ZilberPink.Jets

open scoped Topology
open Filter Set PowerSeries
noncomputable section

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {a b : ℝ}
  {f g : PowerSeries K}

def weight (v : AbsoluteValue K ℝ) (a : ℝ) (f : PowerSeries K) (n : ℕ) :=
  v (coeff n f) * a ^ n

theorem weight_nonneg (ha : 0 ≤ a) (n : ℕ) : 0 ≤ weight v a f n :=
  mul_nonneg (v.nonneg _) (pow_nonneg ha _)

theorem weight_le (hf : HasGaussNorm v a f) (n : ℕ) :
    weight v a f n ≤ gaussNorm v a f := le_gaussNorm v a f hf n

theorem bounded_of_le {c : ℝ} (h : ∀ n, weight v a f n ≤ c) : HasGaussNorm v a f :=
  ⟨c, fun _ ⟨n,hn⟩ => hn ▸ h n⟩

theorem norm_le {c : ℝ} (h : ∀ n, weight v a f n ≤ c) : gaussNorm v a f ≤ c := by
  rw [gaussNorm_eq]
  exact ciSup_le h

theorem norm_nonneg (v : AbsoluteValue K ℝ) (a : ℝ) (f : PowerSeries K) :
    0 ≤ gaussNorm v a f := gaussNorm_nonneg v a f v.nonneg

theorem norm_pos (ha : 0 < a) (hf : HasGaussNorm v a f) (h : f ≠ 0) :
    0 < gaussNorm v a f :=
  lt_of_le_of_ne (norm_nonneg v a f) (Ne.symm ((gaussNorm_eq_zero_iff v a f
    (map_zero v) v.nonneg (fun _ hx => (v.eq_zero).mp hx) ha hf).not.mpr h))

theorem weight_mono (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    weight v b f n ≤ weight v a f n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba n) (v.nonneg _)

theorem bounded_mono (hb : 0 ≤ b) (hba : b ≤ a) (hf : HasGaussNorm v a f) :
    HasGaussNorm v b f :=
  bounded_of_le fun n => (weight_mono hb hba n).trans (weight_le hf n)

theorem bounded_add (hna : IsNonarchimedean v) (ha : 0 ≤ a)
    (hf : HasGaussNorm v a f) (hg : HasGaussNorm v a g) : HasGaussNorm v a (f+g) := by
  apply bounded_of_le (c := max (gaussNorm v a f) (gaussNorm v a g))
  intro n
  unfold weight
  rw [map_add]
  rcases (le_max_iff.mp (hna (coeff n f) (coeff n g))) with h|h
  · exact (mul_le_mul_of_nonneg_right h (pow_nonneg ha _)).trans
      ((weight_le hf n).trans (le_max_left ..))
  · exact (mul_le_mul_of_nonneg_right h (pow_nonneg ha _)).trans
      ((weight_le hg n).trans (le_max_right ..))

theorem bounded_const (x : K) : HasGaussNorm v a (C x) := by
  apply bounded_of_le (c := v x)
  rintro (_|n) <;> simp [weight]

theorem bounded_neg (hf : HasGaussNorm v a f) : HasGaussNorm v a (-f) := by
  simpa [HasGaussNorm] using hf

theorem bounded_sub (hna : IsNonarchimedean v) (ha : 0 ≤ a)
    (hf : HasGaussNorm v a f) (hg : HasGaussNorm v a g) : HasGaussNorm v a (f-g) := by
  rw [sub_eq_add_neg]
  exact bounded_add hna ha hf (bounded_neg hg)

theorem term (v : AbsoluteValue K ℝ) (a : ℝ) (f g : PowerSeries K) (i j : ℕ) :
    v (coeff i f * coeff j g) * a^(i+j) = weight v a f i * weight v a g j := by
  simp only [map_mul,weight,pow_add]
  ring

theorem coeff_product (f g : PowerSeries K) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ Finset.range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem weight_product_le (hna : IsNonarchimedean v) (ha : 0 ≤ a)
    (hf : HasGaussNorm v a f) (hg : HasGaussNorm v a g) (n : ℕ) :
    weight v a (f*g) n ≤ gaussNorm v a f * gaussNorm v a g := by
  obtain ⟨j,hj,H⟩ := hna.finset_image_add_of_nonempty
    (fun i => coeff i f * coeff (n-i) g) (Finset.nonempty_range_add_one (n := n))
  have he : j + (n-j) = n := by simp only [Finset.mem_range] at hj; omega
  unfold weight
  rw [coeff_product]
  calc
    _ ≤ v (coeff j f * coeff (n-j) g) * a^n :=
      mul_le_mul_of_nonneg_right H (pow_nonneg ha _)
    _ = weight v a f j * weight v a g (n-j) := by rw [← term,he]
    _ ≤ _ := mul_le_mul (weight_le hf _) (weight_le hg _) (weight_nonneg ha _) (norm_nonneg ..)

theorem bounded_mul (hna : IsNonarchimedean v) (ha : 0 ≤ a)
    (hf : HasGaussNorm v a f) (hg : HasGaussNorm v a g) : HasGaussNorm v a (f*g) :=
  bounded_of_le (weight_product_le hna ha hf hg)

end
end ZilberPink.Jets

/-!
## Multiplicativity on bounded formal power series

At a strictly smaller positive radius, the weighted coefficients tend
to zero. The first indices attaining the two maxima yield a unique
largest term in the product. Continuity of each coefficient weight
gives the endpoint inequality even if neither supremum is attained.
-/

namespace ZilberPink.Jets

open scoped Topology
open Filter Set PowerSeries
noncomputable section

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {a b : ℝ}
  {f g : PowerSeries K}

private theorem vanishes (hb : 0 < b) (hba : b < a) (hf : HasGaussNorm v a f) :
    Tendsto (weight v b f) atTop (𝓝 0) := by
  have ha := hb.trans hba
  have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hb.le ha.le) ((div_lt_one ha).mpr hba)
  have H := hratio.const_mul (gaussNorm v a f)
  rw [mul_zero] at H
  refine squeeze_zero (weight_nonneg hb.le) ?_ H
  intro n
  have he : weight v b f n = weight v a f n * (b/a)^n := by
    simp only [weight,mul_assoc,← mul_pow,mul_div_cancel₀ b ha.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right (weight_le hf n) (by positivity)

private theorem peak (hb : 0 < b) (hba : b < a) (hf : HasGaussNorm v a f) (h : f ≠ 0) :
    ∃ i, 0 < weight v b f i ∧ (∀ j, weight v b f j ≤ weight v b f i) ∧
      ∀ j < i, weight v b f j < weight v b f i := by
  classical
  have hex : ∃ i, 0 < weight v b f i := by
    by_contra! hn
    exact (norm_pos hb (bounded_mono hb.le hba.le hf) h).not_ge (norm_le hn)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((vanishes hb hba hf).eventually (gt_mem_nhds hi))
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.range (N+i+1)) (weight v b f)
    (Finset.nonempty_range_add_one)
  have him : weight v b f i ≤ weight v b f m := hm _ (Finset.mem_range.mpr (by omega))
  have hall (j) : weight v b f j ≤ weight v b f m := by
    by_cases hj : j < N+i+1
    · exact hm j (Finset.mem_range.mpr hj)
    · exact ((hN j (by omega)).le).trans him
  have H : ∃ j, weight v b f j = weight v b f m := ⟨m,rfl⟩
  refine ⟨Nat.find H,?_⟩
  rw [Nat.find_spec H]
  exact ⟨hi.trans_le him,hall,fun j hj => lt_of_le_of_ne (hall j) (Nat.find_min H hj)⟩

private theorem at_peaks (hna : IsNonarchimedean v) (hb : 0 < b) (hba : b < a)
    (hf : HasGaussNorm v a f) (hg : HasGaussNorm v a g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (x y : ℕ) :
    weight v b f x * weight v b g y ≤ gaussNorm v a (f*g) := by
  obtain ⟨i,ip,im,il⟩ := peak hb hba hf hf0
  obtain ⟨j,jp,jm,jl⟩ := peak hb hba hg hg0
  have he : weight v b (f*g) (i+j) = weight v b f i * weight v b g j := by
    rw [weight, coeff_product, hna.apply_sum_eq_of_lt (k := i) (by simp)]
    · simpa using term v b f g i j
    intro t ht hne
    have hts : t+(i+j-t) = i+j := by simp only [Finset.mem_range] at ht; omega
    have eqt := term v b f g t (i+j-t)
    rw [hts] at eqt
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hb.le (i+j))
    rw [eqt,show i+j-i=j by omega,term]
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact (mul_le_mul_of_nonneg_left (jm _) (weight_nonneg hb.le _)).trans_lt
        (mul_lt_mul_of_pos_right (il _ hlt) jp)
    · exact (mul_le_mul_of_nonneg_right (im _) (weight_nonneg hb.le _)).trans_lt
        (mul_lt_mul_of_pos_left (jl _ (by omega)) ip)
  calc
    _ ≤ weight v b f i * weight v b g j :=
      mul_le_mul (im _) (jm _) (weight_nonneg hb.le _) ip.le
    _ = weight v b (f*g) (i+j) := he.symm
    _ ≤ weight v a (f*g) (i+j) := weight_mono hb.le hba.le _
    _ ≤ _ := weight_le (bounded_mul hna (hb.trans hba).le hf hg) _

private theorem lift_bound {u c : ℝ} (hu : 0 ≤ u)
    (h : ∀ n, weight v a f n * u ≤ c) : gaussNorm v a f * u ≤ c := by
  rcases hu.eq_or_lt with rfl|hp
  · simpa using h 0
  exact (le_div_iff₀ hp).mp (norm_le (fun n => (le_div_iff₀ hp).mpr (h n)))

/-- The formal-series Gauss norm is multiplicative whenever both
factors have bounded weighted coefficients. -/
theorem norm_mul (hna : IsNonarchimedean v) (ha : 0 < a)
    (hf : HasGaussNorm v a f) (hg : HasGaussNorm v a g) :
    gaussNorm v a (f*g) = gaussNorm v a f * gaussNorm v a g := by
  by_cases hf0 : f = 0
  · simp only [hf0,zero_mul,gaussNorm_zero v a (map_zero v)]
  by_cases hg0 : g = 0
  · simp only [hg0,mul_zero,gaussNorm_zero v a (map_zero v)]
  apply le_antisymm (norm_le (weight_product_le hna ha.le hf hg))
  have h (x y : ℕ) : weight v a f x * weight v a g y ≤ gaussNorm v a (f*g) := by
    have hs : Ioo 0 a ⊆ {b | weight v b f x * weight v b g y ≤ gaussNorm v a (f*g)} :=
      fun _ hb => at_peaks hna hb.1 hb.2 hf hg hf0 hg0 x y
    have hc : IsClosed {b | weight v b f x * weight v b g y ≤ gaussNorm v a (f*g)} :=
      isClosed_le (by unfold weight; fun_prop) continuous_const
    exact closure_minimal hs hc (show a ∈ closure (Ioo 0 a) by rw [closure_Ioo ha.ne];exact ⟨ha.le, le_rfl⟩)
  rw [mul_comm (gaussNorm v a f)]
  apply lift_bound (norm_nonneg ..)
  intro y
  rw [mul_comm]
  exact lift_bound (weight_nonneg ha.le _) (fun x => h x y)

end
end ZilberPink.Jets

namespace ZilberPink.Jets

open PowerSeries
noncomputable section

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {a : ℝ}

/-- Formal Hasse derivative. -/
def hasse (j : ℕ) (f : PowerSeries K) : PowerSeries K :=
  mk fun n => ((n+j).choose j : K) * coeff (n+j) f

@[simp] theorem coeff_hasse (j n : ℕ) (f : PowerSeries K) :
    coeff n (hasse j f) = ((n+j).choose j : K) * coeff (n+j) f :=
  coeff_mk ..

@[simp] theorem hasse_zero (f : PowerSeries K) : hasse 0 f = f := by ext; simp

theorem hasse_map {L : Type*} [Field L] (u : K →+* L) (i : ℕ) (f : PowerSeries K) :
    PowerSeries.map u (hasse i f) = hasse i (PowerSeries.map u f) := by
  ext
  simp

theorem hasse_coe (j : ℕ) (f : Polynomial K) :
    hasse j (f : PowerSeries K) = (Polynomial.hasseDeriv j f : Polynomial K) := by
  ext n
  simp [Polynomial.hasseDeriv_coeff]

private theorem hasse_mul_coe (j : ℕ) (f g : Polynomial K) :
    hasse j ((f : PowerSeries K) * (g : PowerSeries K)) =
      ∑ i ∈ Finset.range (j+1), hasse i (f : PowerSeries K) * hasse (j-i) (g : PowerSeries K) := by
  rw [← Polynomial.coe_mul,hasse_coe,Polynomial.hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [hasse_coe,← Polynomial.coe_mul]
  exact map_sum (Polynomial.coeToPowerSeries.ringHom : Polynomial K →+* PowerSeries K)
    (fun i => Polynomial.hasseDeriv i f * Polynomial.hasseDeriv (j-i) g) (Finset.range (j+1))

private theorem coeff_hasse_trunc (f : PowerSeries K) {m n j : ℕ} (h : n + j < m) :
    coeff n (hasse j (trunc m f : PowerSeries K)) = coeff n (hasse j f) := by
  simp only [coeff_hasse,Polynomial.coeff_coe,coeff_trunc,if_pos h]

theorem hasse_mul (j : ℕ) (f g : PowerSeries K) :
    hasse j (f*g) = ∑ i ∈ Finset.range (j+1), hasse i f * hasse (j-i) g := by
  ext n
  let m := n+j+1
  have hm : n+j < m := Nat.lt_succ_self _
  rw [coeff_hasse,coeff_mul_eq_coeff_trunc_mul_trunc f g hm,← coeff_hasse,hasse_mul_coe,
    map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_product,coeff_product]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hi hk
  rw [coeff_hasse_trunc f (by omega),coeff_hasse_trunc g (by omega)]

theorem nat_le_one (hna : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hna _ _).trans (max_le ih (by simp))

theorem weight_hasse (hna : IsNonarchimedean v) (ha : 0 < a)
    {f : PowerSeries K} (hf : HasGaussNorm v a f) (j n : ℕ) :
    weight v a (hasse j f) n * a^j ≤ gaussNorm v a f := by
  calc
    _ = v ((n+j).choose j : K) * weight v a f (n+j) := by
      simp only [weight,coeff_hasse,map_mul,pow_add,mul_assoc]
    _ ≤ 1 * weight v a f (n+j) := mul_le_mul_of_nonneg_right (nat_le_one hna _) (weight_nonneg ha.le _)
    _ ≤ _ := by rw [one_mul]; exact weight_le hf _

theorem bounded_hasse (hna : IsNonarchimedean v) (ha : 0 < a)
    {f : PowerSeries K} (hf : HasGaussNorm v a f) (j : ℕ) :
    HasGaussNorm v a (hasse j f) :=
  bounded_of_le fun n => (le_div_iff₀ (pow_pos ha j)).mpr (weight_hasse hna ha hf j n)

end
end ZilberPink.Jets

/-!
## Bounds from products of divided derivatives

The size used below is the square root of the Gauss norm of the square.
It works at radii where the series itself may have unbounded coefficients.
-/

namespace ZilberPink.Jets

open PowerSeries
noncomputable section

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {a : ℝ} {f g : PowerSeries K}

def size (v : AbsoluteValue K ℝ) (a : ℝ) (f : PowerSeries K) :=
  Real.sqrt (gaussNorm v a (f*f))

theorem size_nonneg (v : AbsoluteValue K ℝ) (a : ℝ) (f : PowerSeries K) :
    0 ≤ size v a f := Real.sqrt_nonneg _

theorem size_pos (ha : 0 < a) (hf : HasGaussNorm v a (f*f)) (h : f ≠ 0) :
    0 < size v a f := Real.sqrt_pos.mpr (norm_pos ha hf (mul_ne_zero h h))

theorem size_sq (v : AbsoluteValue K ℝ) (a : ℝ) (f : PowerSeries K) :
    size v a f ^ 2 = gaussNorm v a (f*f) := Real.sq_sqrt (norm_nonneg ..)

theorem cross (hna : IsNonarchimedean v) (ha : 0 < a)
    (hf : HasGaussNorm v a (f*f)) (hg : HasGaussNorm v a (g*g))
    (hfg : HasGaussNorm v a (f*g)) :
    gaussNorm v a (f*g) = size v a f * size v a g := by
  have he : gaussNorm v a (f*g) ^ 2 = (size v a f * size v a g) ^ 2 := by
    rw [mul_pow, size_sq, size_sq, ← norm_mul hna ha hf hg, pow_two,
      ← norm_mul hna ha hfg hfg,show f*g*(f*g) = f*f*(g*g) by ring]
  exact (sq_eq_sq₀ (norm_nonneg ..) (mul_nonneg (size_nonneg ..) (size_nonneg ..))).mp he

theorem coeff_le_size {j : ℕ} (h : HasGaussNorm v a (hasse j f * hasse j f)) :
    v (coeff j f) ≤ size v a (hasse j f) := by
  apply (sq_le_sq₀ (v.nonneg _) (size_nonneg ..)).mp
  rw [size_sq]
  have H := weight_le h 0
  simpa only [weight,coeff_product,zero_add,Finset.sum_range_one,two_mul,
    Nat.sub_zero,coeff_hasse,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    map_mul,pow_two] using H

def interior (j : ℕ) := ((Finset.range (j+1)).erase 0).erase j

theorem interior_lt {i j : ℕ} (hi : i ∈ interior j) : 0 < i ∧ i < j := by
  simp only [interior,Finset.mem_erase,Finset.mem_range] at hi
  omega

theorem isolate (f : PowerSeries K) {j : ℕ} (hj : 0 < j) :
    C (2:K) * (f * hasse j f) = hasse j (f*f) -
      ∑ i ∈ interior j, hasse i f * hasse (j-i) f := by
  have hzero : 0 ∈ Finset.range (j+1) := by simp
  have hjmem : j ∈ (Finset.range (j+1)).erase 0 := by simp [hj.ne']
  rw [hasse_mul,← Finset.add_sum_erase _ _ hzero,← Finset.add_sum_erase _ _ hjmem]
  simp only [hasse_zero,Nat.sub_zero,Nat.sub_self,interior,map_ofNat]
  ring

theorem norm_sub_sum_le (hna : IsNonarchimedean v) (ha : 0 ≤ a)
    {c : ℝ} {s : Finset ℕ} {u : ℕ → PowerSeries K}
    (hf : ∀ n, weight v a f n ≤ c)
    (hu : ∀ i ∈ s, ∀ n, weight v a (u i) n ≤ c) :
    gaussNorm v a (f - ∑ i ∈ s, u i) ≤ c := by
  apply norm_le
  intro n
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using hf n
  obtain ⟨i,hi,H⟩ := hna.finset_image_add_of_nonempty (fun i => coeff n (u i)) hs
  unfold weight
  rw [map_sub,map_sum,sub_eq_add_neg]
  rcases le_max_iff.mp (hna (coeff n f) (-(∑ i ∈ s, coeff n (u i)))) with H'|H'
  · exact (mul_le_mul_of_nonneg_right H' (pow_nonneg ha n)).trans (hf n)
  rw [map_neg_eq_map] at H'
  exact (mul_le_mul_of_nonneg_right (H'.trans H) (pow_nonneg ha n)).trans (hu i hi n)

end
end ZilberPink.Jets

/-!
## The denominator of a rational series

The identity with polynomials may hold in a larger field. Only the
series coefficients and the denominator roots need to belong to the
valued field. A root on the boundary of the disk is allowed.
-/

namespace ZilberPink.Jets

open PowerSeries
noncomputable section

variable {K L : Type*} [Field K] [Field L] {v : AbsoluteValue K ℝ} {a : ℝ}
  {f : PowerSeries K} {e : K →+* L} {p q : Polynomial L}

/-- Cancel one linear factor by propagating the coefficient bound. -/
theorem peel (hna : IsNonarchimedean v) (ha : 0 < a) {u : K}
    (hu : a ≤ v u) (hf : HasGaussNorm v a (f * (X - C u))) : HasGaussNorm v a f := by
  let g := f * (X - C u)
  let A := max (weight v a f 0) (gaussNorm v a g / a)
  apply bounded_of_le (c := A)
  intro n
  induction n with
  | zero => exact le_max_left ..
  | succ n ih =>
    have hX : coeff (n+1) (f * X) = coeff n f := by
      simpa only [pow_one] using coeff_mul_X_pow f 1 n
    have he : coeff (n+1) f * u = coeff n f - coeff (n+1) g := by
      simp only [g,mul_sub,map_sub,hX,coeff_mul_C,sub_sub_cancel]
    have hb : weight v a f (n+1) ≤ v (coeff n f - coeff (n+1) g) * a^n := by
      rw [← he,map_mul,weight,pow_succ,mul_assoc,mul_comm (a^n)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (pow_nonneg ha.le _)) (v.nonneg _)
    apply hb.trans
    rw [sub_eq_add_neg]
    rcases le_max_iff.mp (hna (coeff n f) (-coeff (n+1) g)) with h|h
    · exact (mul_le_mul_of_nonneg_right h (pow_nonneg ha.le _)).trans ih
    rw [map_neg_eq_map] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg ha.le _)).trans (?_ : _ ≤ A)
    apply le_trans _ (le_max_right ..)
    apply (le_div_iff₀ ha).mpr
    simpa only [weight,pow_succ,mul_assoc] using weight_le hf (n+1)

private theorem constant_denominator (ha : 0 ≤ a) {c : L} (hc : c ≠ 0)
    (he : PowerSeries.map e f * C c = (p : PowerSeries L)) : HasGaussNorm v a f := by
  apply bounded_of_le (c := ∑ n ∈ Finset.range (p.natDegree + 1), weight v a f n)
  intro n
  by_cases h : n ≤ p.natDegree
  · exact Finset.single_le_sum (fun k _ => weight_nonneg ha k) (Finset.mem_range.mpr (by omega))
  have H := congrArg (coeff n) he
  rw [coeff_mul_C,coeff_map,Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h)] at H
  have hn : coeff n f = 0 := by
    apply e.injective
    simpa using (mul_eq_zero.mp H).resolve_right hc
  rw [weight,hn,map_zero,zero_mul]
  exact Finset.sum_nonneg (fun k _ => weight_nonneg ha k)

/-- A denominator with roots of absolute value at least the target
radius gives bounded weighted coefficients, even when the polynomial
identity is expressed over a larger algebraically closed field. -/
theorem rational_radius [IsAlgClosed L] (hna : IsNonarchimedean v) (ha : 0 < a)
    (he : PowerSeries.map e f * (q : PowerSeries L) = (p : PowerSeries L))
    (hq : q ≠ 0) (hr : ∀ z, q.IsRoot z → ∃ u, e u = z ∧ a ≤ v u) :
    HasGaussNorm v a f := by
  generalize hk : q.natDegree = k
  induction k using Nat.strong_induction_on generalizing f q with
  | h k ih =>
    by_cases hd : q.natDegree = 0
    · have hq' := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hc : q.coeff 0 ≠ 0 := fun h => hq (hq'.trans (by rw [h,map_zero]))
      rw [hq',Polynomial.coe_C] at he
      exact constant_denominator ha.le hc he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q (by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast hd)
    obtain ⟨u,rfl,hu⟩ := hr z hz
    obtain ⟨r,hqr⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hr0 : r ≠ 0 := fun h => hq (by rw [hqr,h,mul_zero])
    have hlt : r.natDegree < k := by
      rw [← hk,hqr,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hr0,
        Polynomial.natDegree_X_sub_C]
      omega
    apply peel hna ha hu
    apply ih r.natDegree hlt (q := r) _ hr0 _ rfl
    · rw [hqr,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C] at he
      simpa only [map_mul,map_sub,PowerSeries.map_X,PowerSeries.map_C,mul_assoc] using he
    · intro z hz
      apply hr z
      simp only [Polynomial.IsRoot] at hz ⊢
      rw [hqr,Polynomial.eval_mul,hz,mul_zero]

end
end ZilberPink.Jets
