import ZilberPink.LineApproxStrict

/-!
# Uniform deeper approximations around a residue-independent point

One arithmetic threshold applies throughout the
disk. Its exponent is chosen before the covering
polynomial or the degree of a rounded polynomial.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Metric Coordinates
open scoped Topology

private theorem size_X : size X = 1 := by
  simp [size,poly,logMahlerMeasure_eq_log_MahlerMeasure,mahlerMeasure_eq_leadingCoeff_mul_prod_roots]

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec 1}

def fineDepth (u : ℕ → ℕ) (κ : ℝ) (a : ℕ) : ℝ := fineScale u κ a * Real.log (fineScale u κ a)

theorem exists_deeper (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) :
    ∃ e : ℝ, 0 < e ∧ e < κ ∧ ∀ᶠ a in (L : Filter ℕ),
      Real.exp (-fineScale u e a) ≤ ‖x a 0‖ ∧
      ∀ t : ℂ, dist (x a 0) t ≤ Real.exp (-(4*fineDepth u κ a)) →
        ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧ f.natDegree ≠ 0 ∧ size f ≤ fineScale u e a ∧
          (poly f).eval z = 0 ∧ ‖t-z‖ < Real.exp (-(8*fineDepth u κ a)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hk
  have h₀ := hu.1.trans_lt hr
  obtain ⟨m,hm',hh⟩ := exists_uniform_threshold hu hm hi hr
  obtain ⟨b,s,hb,hb',hs,h⟩ := exists_exponents h₀ hr' hm'
  obtain ⟨e,he,he'⟩ := exists_between hb'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  refine ⟨e,(h₀.trans hb).trans he,he',?_⟩
  filter_upwards [hv.eventually (eventually_gt_atTop 1),hv.eventually h,hv.eventually (scale_loss 8888 he),
    hm 0 b (hr.trans hb),hh] with a ha h he' ht hh
  let v := (u a:ℝ)
  let i := ⌈2*v^s⌉₊
  let k := v^κ
  let d := k*Real.log k
  have hkr : 1 < v^r := Real.one_lt_rpow ha h₀
  have hkr' : v^r ≤ k := Real.rpow_le_rpow_of_exponent_le ha.le hr'.le
  have hk' := hkr.trans_le hkr'
  have hd : 0 < d := mul_pos (zero_lt_one.trans hk') (Real.log_pos hk')
  have hH : 1 ≤ v^s := Real.one_le_rpow ha.le hs.le
  have hB : 1 ≤ v^b := Real.one_le_rpow ha.le (h₀.trans hb).le
  have h₁ : 0 < i := Nat.ceil_pos.mpr (by positivity)
  have h₂ : i^m ≤ u a := Nat.cast_le.mp (show ((i^m:ℕ):ℝ) ≤ u a by rw [Nat.cast_pow]; exact h.2.2)
  have hrB : v^r ≤ v^b := Real.rpow_le_rpow_of_exponent_le ha.le hb.le
  have htest (f : Polynomial ℤ) (hf : f ≠ 0) (hs : size f ≤ v^s) :
      ∀ y ∈ ball (x a) (fineRadius u r a), Real.exp (-(v^r)) < ‖(poly f).eval (y 0)‖ := by
    have hc : 2*size f ≤ i := (mul_le_mul_of_nonneg_left hs (by norm_num)).trans (Nat.le_ceil _)
    exact hh i h₁ h₂ f hf hc
  constructor
  · have hh := htest X X_ne_zero (size_X.trans_le hH) _ (mem_ball_self (Real.exp_pos _))
    simp only [poly,Polynomial.map_X,eval_X] at hh
    exact (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le ha.le (hb.trans he).le))).trans hh.le
  intro t hδ
  change dist _ _ ≤ Real.exp (-(4*d)) at hδ
  have hp : Real.exp (-(4*d)) < fineRadius u r a := by
    have he := mul_le_mul hkr' (Real.log_le_log (zero_lt_one.trans hkr) hkr') (Real.log_nonneg hkr.le)
      (zero_lt_one.trans hk').le
    apply Real.exp_lt_exp.mpr
    change -(4*d) < -v^r*Real.log (v^r)
    unfold d at hd ⊢
    linarith only [he,hd]
  have hy : (fun _ : Fin 1 => t) ∈ ball (x a) (fineRadius u r a) := by
    rw [mem_ball,dist_comm,dist_eq_norm]
    apply (pi_norm_lt_iff (Real.exp_pos _)).mpr
    intro j
    rw [Subsingleton.elim j 0]
    exact dist_eq_norm (x a 0) t ▸ hδ.trans_lt hp
  have hbnd : ‖t‖ ≤ Real.exp (8*v^b) := by
    have h₁ := norm_sub_norm_le t (x a 0)
    rw [← dist_eq_norm,dist_comm] at h₁
    have h₂ : Real.exp (-(4*d)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [show 8*v^b = v^b + 7*v^b by ring,Real.exp_add]
    change ‖x a 0‖ ≤ Real.exp (v^b) at ht
    nlinarith [Real.add_one_le_exp (7*v^b),Real.add_one_le_exp (v^b)]
  have hh' (f : Polynomial ℤ) (hf : f ≠ 0) (hs : size f ≤ v^s) : Real.exp (-(8*v^b)) ≤ ‖(poly f).eval t‖ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (htest f hf hs _ hy).le
  change 4*d ≤ (v^b)^2 ∧ 2*d ≤ v^b*v^s ∧ _ at h
  obtain ⟨f,z,hf,hg,hs,hz,hz'⟩ := exists_root_of_tests (L:=8*d) (by positivity) (zero_le_one.trans hH)
    (by linarith) (by nlinarith only [h.1,sq_nonneg (v^b)]) (by linarith only [h.2.1]) hbnd hh'
  refine ⟨f,z,hf,hg,?_,hz,hz'⟩
  change size f ≤ v^e
  change 8888 * v^b ≤ v^e at he'
  linarith only [hs,he']

end
end ZilberPink.Precision.LineApprox
