import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ZilberPink.ClusterCoefficients
import ZilberPink.LineApproxSize

/-!
# A discriminant bound allowing repeated roots

The ordinary discriminant vanishes at repeated roots. We use the
lowest nonzero coefficient of the polynomial in `T` obtained from
the resultant of `P(X)` and `P(X+T)`. It retains all differences
between unequal root values, counted with their multiplicities.
-/

namespace ZilberPink.Precision.LineApprox.RootCluster

open Polynomial
noncomputable section

/-- Distinct indices label roots, with repeated values retained. -/
abbrev entries (q : Polynomial ℂ) := q.roots.toEnumFinset

theorem card_entries (q : Polynomial ℂ) : (entries q).card = q.natDegree := by
  rw [entries, Multiset.card_toEnumFinset, (IsAlgClosed.splits q).natDegree_eq_card_roots]

theorem prod_entries {A : Type*} [CommMonoid A] (q : Polynomial ℂ) (f : ℂ → A) :
    (q.roots.map f).prod = ∏ i ∈ entries q, f i.1 := by
  conv_lhs => rw [← Multiset.map_toEnumFinset_fst q.roots, Multiset.map_map]
  rfl

def differences (p : Polynomial ℤ) : Polynomial ℤ :=
  let f := p.map C
  f.resultant (f.comp (X + C X)) p.natDegree p.natDegree

private theorem eval_differences (p : Polynomial ℤ) (t : ℂ) :
    (poly (differences p)).eval t =
      (poly p).resultant ((poly p).comp (X+C t)) p.natDegree p.natDegree := by
  let φ := eval₂RingHom (Int.castRingHom ℂ) t
  have he : φ.comp C = Int.castRingHom ℂ := by ext; simp [φ]
  rw [poly, ← eval₂_eq_eval_map]
  change φ (differences p) = _
  unfold differences
  rw [← resultant_map_map, map_comp, map_map, he, Polynomial.map_add, map_X, map_C]
  have hx : φ X = t := eval₂_X _ _
  rw [hx]

theorem differences_eq (p : Polynomial ℤ) :
    poly (differences p) = C ((poly p).leadingCoeff ^ (2*p.natDegree)) *
      ∏ i ∈ entries (poly p), ∏ j ∈ entries (poly p), (X+C (i.1-j.1)) := by
  let q := poly p
  have hd : q.natDegree = p.natDegree := degree_poly p
  have hs := IsAlgClosed.splits q
  apply Polynomial.funext
  intro t
  rw [eval_differences, ← hd]
  have hdeg : (q.comp (X+C t)).natDegree ≤ q.natDegree :=
    natDegree_comp_le.trans_eq (by rw [natDegree_X_add_C,mul_one])
  change q.resultant (q.comp (X+C t)) q.natDegree q.natDegree = _
  rw [resultant_eq_prod_eval _ _ _ hdeg hs, prod_entries, eval_mul, eval_C]
  simp only [eval_prod,eval_add,eval_X,eval_C,eval_comp]
  have hx (x : ℂ) : q.eval (x+t) =
      q.leadingCoeff * ∏ j ∈ entries q, (t+(x-j.1)) := by
    rw [hs.eval_eq_prod_roots, prod_entries]
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by ring
  simp_rw [hx]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_entries, ← mul_assoc, ← pow_add, ← two_mul]

private def trailing : Polynomial ℂ →* ℂ where
  toFun := trailingCoeff
  map_one' := by simp [trailingCoeff]
  map_mul' := trailingCoeff_mul

private theorem trailing_linear (x y : ℂ) :
    trailing (X+C (x-y)) = if x = y then 1 else x-y := by
  split_ifs with h
  · simp [h,trailing,trailingCoeff]
  change (X+C (x-y)).trailingCoeff = x-y
  rw [trailingCoeff_eq_coeff_zero]
  · simp
  simpa using sub_ne_zero.mpr h

private theorem norm_trailing {p : Polynomial ℤ} (h : trailing (poly p) ≠ 0) :
    1 ≤ ‖trailing (poly p)‖ := by
  have he : trailing (poly p) = (p.coeff (poly p).natTrailingDegree : ℂ) :=
    coeff_map _ _
  rw [he] at h ⊢
  exact int_norm (Int.cast_ne_zero.mp h)

/-- Equal root values contribute one, even if their indices are different. -/
def sep (x y : ℂ) : ℝ := if x = y then 1 else ‖x-y‖

theorem sep_pos (x y : ℂ) : 0 < sep x y := by
  unfold sep
  split_ifs with h
  · exact zero_lt_one
  exact norm_pos_iff.mpr (sub_ne_zero.mpr h)

theorem difference_bound {p : Polynomial ℤ} (hp : p ≠ 0) :
    1 ≤ ‖(poly p).leadingCoeff‖^(2*p.natDegree) *
      ∏ i ∈ entries (poly p), ∏ j ∈ entries (poly p), sep i.1 j.1 := by
  have ht (c : ℂ) : trailing (C c) = c := by simp [trailing, trailingCoeff]
  have he : ‖trailing (poly (differences p))‖ = ‖(poly p).leadingCoeff‖^(2*p.natDegree) *
      ∏ i ∈ entries (poly p), ∏ j ∈ entries (poly p), sep i.1 j.1 := by
    rw [differences_eq, map_mul, ht, norm_mul, norm_pow]
    simp only [map_prod, trailing_linear, norm_prod, apply_ite norm, norm_one, sep]
  rw [← he]
  apply norm_trailing
  apply norm_pos_iff.mp
  rw [he]
  exact mul_pos (pow_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (poly_ne hp))) _)
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => sep_pos _ _)

end
end ZilberPink.Precision.LineApprox.RootCluster

/-!
## Concentration at a single root

If a very small disk contains many roots with multiplicity, one
root must account for at least half of the total in the disk.
The quantitative threshold uses the degree and log Mahler measure.
-/

namespace ZilberPink.Precision.LineApprox.RootCluster

open Polynomial Real
noncomputable section

private def saving (x y : ℂ) := 1 + posLog ‖x‖ + posLog ‖y‖ - log (sep x y)

private theorem log_two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem saving_nonneg (x y : ℂ) : 0 ≤ saving x y := by
  have h : sep x y ≤ 2 * max 1 ‖x‖ * max 1 ‖y‖ := by
    have ha := le_max_left 1 ‖x‖
    have hb := le_max_left 1 ‖y‖
    have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ max 1 ‖x‖) hb
    have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ max 1 ‖y‖) ha
    unfold sep
    split_ifs
    · linarith only [h₁,ha]
    linarith only [h₁,h₂, le_max_right 1 ‖x‖,le_max_right 1 ‖y‖,norm_sub_le x y]
  have he := log_le_log (sep_pos x y) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
  rw [saving, posLog_eq_log_max_one (norm_nonneg x), posLog_eq_log_max_one (norm_nonneg y)]
  linarith only [he,log_two]

private theorem saving_near {a : ℝ} {x y z : ℂ} (h : x ≠ y)
    (hx : ‖x-z‖ ≤ exp (-a)) (hy : ‖y-z‖ ≤ exp (-a)) : a ≤ saving x y := by
  have hd : sep x y ≤ 2 * exp (-a) := by
    rw [sep,if_neg h,show x-y = (x-z)-(y-z) by abel]
    linarith only [norm_sub_le (x-z) (y-z),hx,hy]
  have he := log_le_log (sep_pos x y) hd
  rw [log_mul (by norm_num) (exp_ne_zero _), log_exp] at he
  unfold saving
  linarith only [he,log_two,posLog_nonneg (x:=‖x‖),posLog_nonneg (x:=‖y‖)]

private theorem saving_bound {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∑ i ∈ entries (poly p), ∑ j ∈ entries (poly p), saving i.1 j.1 ≤ 2 * p.natDegree * size p := by
  let S := entries (poly p)
  have hd : S.card = p.natDegree := (card_entries _).trans (degree_poly _)
  have h₁ (i : ℂ × ℕ) : 0 < ∏ j ∈ S, sep i.1 j.1 :=
    Finset.prod_pos fun _ _ => sep_pos _ _
  have hlc := zero_lt_one.trans_le (one_le_lc hp)
  have h := log_nonneg (difference_bound hp)
  rw [log_mul (pow_pos hlc _).ne' (Finset.prod_pos (fun i _ => h₁ i)).ne',
    log_pow,log_prod (fun i _ => (h₁ i).ne')] at h
  have he (i : ℂ × ℕ) : log (∏ j ∈ S, sep i.1 j.1) = ∑ j ∈ S, log (sep i.1 j.1) :=
    log_prod fun _ _ => (sep_pos _ _).ne'
  simp_rw [he] at h
  have hM : (poly p).logMahlerMeasure = log ‖(poly p).leadingCoeff‖ +
      ∑ i ∈ S, posLog ‖i.1‖ := by
    rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
    conv_lhs => rw [← Multiset.map_toEnumFinset_fst (poly p).roots,Multiset.map_map]
    rfl
  change ∑ i ∈ S, ∑ j ∈ S, saving i.1 j.1 ≤ _
  simp only [saving, Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, hd, size, hM]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  nlinarith only [h, sq_nonneg (p.natDegree:ℝ)]

/-- The sublist of roots in a disk of radius `exp (-a)`. -/
def nearby (p : Polynomial ℤ) (z : ℂ) (a : ℝ) : Finset (ℂ × ℕ) :=
  (entries (poly p)).filter fun i => ‖i.1-z‖ ≤ exp (-a)

theorem heavy_root {p : Polynomial ℤ} (hp : p ≠ 0) {z : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : 4 * (p.natDegree:ℝ) * size p < ((nearby p z a).card:ℝ) ^ 2 * a) :
    ∃ β : ℂ, ‖β-z‖ ≤ exp (-a) ∧ (nearby p z a).card < 2 * (poly p).roots.count β := by
  classical
  by_contra! hh
  let S := entries (poly p)
  let T := nearby p z a
  have hT : T ⊆ S := Finset.filter_subset _ _
  have near (i : ℂ × ℕ) (hi : i ∈ T) : ‖i.1-z‖ ≤ exp (-a) := (Finset.mem_filter.mp hi).2
  have row (i : ℂ × ℕ) (hi : i ∈ T) :
      (T.card:ℝ) / 2 * a ≤ ∑ j ∈ S, saving i.1 j.1 := by
    let U := T.filter fun j => j.1 ≠ i.1
    have hm : (T.filter fun j => j.1 = i.1).card ≤ (poly p).roots.count i.1 := by
      calc
        _ ≤ (S.filter fun j => j.1 = i.1).card := Finset.card_le_card (Finset.filter_subset_filter _ hT)
        _ = _ := by simp [S, entries]
    have hc : T.card ≤ 2 * U.card := by
      have he := Finset.card_filter_add_card_filter_not (s := T) (fun j => j.1 = i.1)
      have hmult : 2*(poly p).roots.count i.1 ≤ T.card := hh _ (near i hi)
      change _ + U.card = _ at he
      omega
    have hc' : (T.card:ℝ) / 2 ≤ U.card := by
      have he : (T.card:ℝ) ≤ 2 * U.card := by exact_mod_cast hc
      linarith
    calc
      _ ≤ (U.card:ℝ) * a := mul_le_mul_of_nonneg_right hc' ha
      _ = ∑ _ ∈ U, a := by simp
      _ ≤ ∑ j ∈ U, saving i.1 j.1 := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hj
        exact saving_near hd.symm (near i hi) (near j ht)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hT)
        (fun _ _ _ => saving_nonneg _ _)
  have hbound : (T.card:ℝ)^2*a/2 ≤ 2 * p.natDegree * size p := by
    calc
      _ = ∑ _ ∈ T, (T.card:ℝ)/2*a := by simp; ring
      _ ≤ ∑ i ∈ T, ∑ j ∈ S, saving i.1 j.1 := Finset.sum_le_sum row
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, saving i.1 j.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Finset.sum_nonneg fun _ _ => saving_nonneg _ _)
      _ ≤ _ := saving_bound hp
  change 4 * (p.natDegree:ℝ) * size p < (T.card:ℝ)^2 * a at h
  linarith only [hbound,h]

end
end ZilberPink.Precision.LineApprox.RootCluster

/-!
## Roots of an integer polynomial small on a disk

The Mahler measure after translation and dilation bounds the
individual losses from below, even when a root is the center.
-/

namespace ZilberPink.Precision.LineApprox.RootCluster

open Polynomial Real LocalPacket.Cluster
noncomputable section

private theorem disk_bound {q : Polynomial ℂ} {A : ℝ} (hA : 0 < A)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ A) : q.mahlerMeasure ≤ A := by
  have hb : (C (A:ℂ)⁻¹ * q).mahlerMeasure ≤ 1 := by
    apply mahler_le le_rfl
    intro z hz
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
      inv_mul_le_iff₀ hA,mul_one]
    exact h z hz
  rwa [mahlerMeasure_mul, mahlerMeasure_const, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hA,inv_mul_le_iff₀ hA,mul_one] at hb

theorem disk_measure (q : Polynomial ℂ) (t : ℂ) {r : ℝ} (hr : 0 < r) :
    (q.comp (scale t r)).mahlerMeasure = ‖q.leadingCoeff‖ * ∏ i ∈ entries q, max r ‖i.1-t‖ := by
  classical
  have h (S : Finset (ℂ × ℕ)) : ((∏ i ∈ S, (X-C i.1)).comp (scale t r)).mahlerMeasure =
      ∏ i ∈ S, max r ‖i.1-t‖ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hx := scale_product t {i.1} hr
      simp only [Finset.prod_singleton] at hx
      rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_comp,mahlerMeasure_mul,hx,ih]
  conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots,prod_entries]
  rw [mul_comp,C_comp,mahlerMeasure_mul,mahlerMeasure_const,h]

theorem disk_log {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℂ} {R A : ℝ}
    (h : ∀ z : ℂ, ‖z-t‖ ≤ exp (-R) → ‖(poly p).eval z‖ ≤ exp (-A)) :
    ∑ i ∈ entries (poly p), log (max (exp (-R)) ‖i.1-t‖) ≤ -A := by
  have hb : ((poly p).comp (scale t (exp (-R)))).mahlerMeasure ≤ exp (-A) := by
    refine disk_bound (exp_pos _) fun z hz => ?_
    rw [eval_comp]
    apply h
    simp only [scale,eval_add,eval_mul,eval_X,eval_C,add_sub_cancel_right,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le hz
  rw [disk_measure _ _ (exp_pos _)] at hb
  have hpos (i : ℂ × ℕ) : 0 < max (exp (-R)) ‖i.1-t‖ := (exp_pos _).trans_le (le_max_left ..)
  have hprod : 0 < ∏ i ∈ entries (poly p), max (exp (-R)) ‖i.1-t‖ := Finset.prod_pos fun i _ => hpos i
  have he := log_le_log hprod ((le_mul_of_one_le_left hprod.le (one_le_lc hp)).trans hb)
  rwa [log_prod (fun i _ => (hpos i).ne'), log_exp] at he

/-- A small value throughout a disk forces many nearby roots. The
count includes multiplicities and the radius used to count roots
can be much larger than the test disk. -/
theorem count_nearby {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℂ} {R A a : ℝ}
    (ha : 0 ≤ a) (h : ∀ z : ℂ, ‖z-t‖ ≤ exp (-R) → ‖(poly p).eval z‖ ≤ exp (-A)) :
    A ≤ p.natDegree * a + (nearby p t a).card * R := by
  have hz (z : ℂ) : -log (max (exp (-R)) ‖z-t‖) ≤ a + if ‖z-t‖ ≤ exp (-a) then R else 0 := by
    split_ifs with he
    · have hu := log_le_log (exp_pos (-R)) (le_max_left (exp (-R)) ‖z-t‖)
      rw [log_exp] at hu
      linarith only [hu,ha]
    have hu := log_le_log (exp_pos (-a)) ((le_of_not_ge he).trans (le_max_right (exp (-R)) _))
    rw [log_exp] at hu
    linarith only [hu]
  let S := entries (poly p)
  have hb := Finset.sum_le_sum (s := S) (fun i _ => hz i.1)
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_filter] at hb
  simp only [Finset.sum_const,nsmul_eq_mul,show S.card = p.natDegree from
    (card_entries _).trans (degree_poly _)] at hb
  have hm := disk_log hp h
  change -(∑ i ∈ entries (poly p), log (max (exp (-R)) ‖i.1-t‖)) ≤
    (p.natDegree:ℝ)*a + (nearby p t a).card*R at hb
  linarith only [hm,hb]

/-- Many sufficiently close roots must include a root of large multiplicity. -/
theorem multiplicity_of_small_disk {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℂ} {R A a m : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (h : ∀ z : ℂ, ‖z-t‖ ≤ exp (-R) → ‖(poly p).eval z‖ ≤ exp (-A))
    (hmass : p.natDegree*a + 2*m*R ≤ A) (hcost : p.natDegree * size p < m^2*a) :
    ∃ β : ℂ, ‖β-t‖ ≤ exp (-a) ∧ m < (poly p).roots.count β := by
  have hc : 2*m ≤ (nearby p t a).card :=
    le_of_mul_le_mul_right (add_le_add_iff_left _ |>.mp (hmass.trans (count_nearby hp ha h))) hR
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ 2*m) hc 2) ha
  obtain ⟨β,hβ,hn⟩ := heavy_root hp ha (z := t) (by linarith only [h',hcost])
  refine ⟨β,hβ,?_⟩
  have hd : ((nearby p t a).card:ℝ) < 2 * ((poly p).roots.count β : ℝ) := by exact_mod_cast hn
  linarith only [hc,hd]

end
end ZilberPink.Precision.LineApprox.RootCluster
