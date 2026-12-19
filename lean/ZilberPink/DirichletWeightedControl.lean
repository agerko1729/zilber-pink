import ZilberPink.DirichletWeightedStep

/-!
# Two smooth tests for the error above an infimum
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Set Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {K : Set ℂ} {f q e : ℂ → ℝ} {M r : ℝ} {c : ℂ}

def deficit (K : Set ℂ) (f q e : ℂ → ℝ) (A : ℝ) (g : ℂ → ℝ) :=
  A * moment K f (g-e) + moment K q (g-e)

theorem deficit_nonneg (hk : IsCompact K) (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ q x)
    {A : ℝ} (hA : 0 ≤ A) {g : ℂ → ℝ} (hg : ∀ x ∈ K, e x ≤ g x) :
    0 ≤ deficit K f q e A g := by
  have ha : ∀ x ∈ K, 0 ≤ (g-e) x := fun x hx => sub_nonneg.mpr (hg x hx)
  exact add_nonneg (mul_nonneg hA (moment_nonneg hk (fun x _ => hn x) ha))
    (moment_nonneg hk (fun x _ => hm x) ha)

theorem deficit_bound (hk : IsCompact K) (hf : ContinuousOn f K) (hq : ContinuousOn q K)
    (he : ContinuousOn e K) {A : ℝ} (hA : 0 ≤ A) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ g : ℂ → ℝ, ContinuousOn g K → (∀ x ∈ K, e x ≤ g x) →
        deficit K f q e A g ≤ B * ∫ x in K, (g x - e x) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hq
  refine ⟨A*|C|+|D|,by positivity,fun g hg hg' => ?_⟩
  have ha : ∀ x ∈ K, 0 ≤ (g-e) x := fun x hx => sub_nonneg.mpr (hg' x hx)
  have hc := moment_bound hk hf (hg.sub he)
    (fun x hx => (le_abs_self _).trans ((hC x hx).trans (le_abs_self C))) ha
  have hd := moment_bound hk hq (hg.sub he)
    (fun x hx => (le_abs_self _).trans ((hD x hx).trans (le_abs_self D))) ha
  exact (add_le_add (mul_le_mul_of_nonneg_left hc hA) hd).trans_eq (by ring)

theorem deficit_step (hk : IsCompact K) (he : ContinuousOn e K) (he0 : ∀ x ∈ K, 0 ≤ e x)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (htf : cthickening r (tsupport f) ⊆ K)
    (hq : ContDiff ℝ ∞ q) (hcq : HasCompactSupport q) (hm : ∀ x, 0 ≤ q x)
    (htq : cthickening r (tsupport q) ⊆ K) (hqf : ∀ x ∈ K, operator (-c) f x ≤ q x)
    (hneg : moment K (operator (-c) f) e < 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (s ε : ℝ), 0 ≤ s → s ≤ 1 → s ≤ r → s ≤ ε →
      ∀ g h : ℂ → ℝ, Continuous g → Continuous h → (∀ x ∈ K, e x ≤ g x) → (∫ x in K, g x) ≤ M →
        (∀ x ∈ K, h x ≤ step c g (s,x) + s^2/4*ε) →
          deficit K f q e A h ≤ deficit K f q e A g + s^2/4 * (A*deficit K f q e A g - 3 + B*ε) := by
  obtain ⟨Bf,hBf,hsf⟩ := step_moment (c := c) (M := M) hk hf hcf hn htf
  obtain ⟨Bq,hBq,hsq⟩ := step_moment (c := c) (M := M) hk hq hcq hm htq
  have hf' := (contDiff_operator hf (-c)).continuous
  have hq' := (contDiff_operator hq (-c)).continuous
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hq'.continuousOn
  let A := (3+|C| * |M|) / (-moment K (operator (-c) f) e)
  have hA : 0 < A := div_pos (by positivity) (neg_pos.mpr hneg)
  have hA' : A * moment K (operator (-c) f) e + |C| * |M| = -3 := by
    have ht := div_mul_cancel₀ (3+|C| * |M|) (neg_pos.mpr hneg).ne'
    change A * -moment K (operator (-c) f) e = _ at ht
    linarith only [ht]
  refine ⟨A,A*Bf+Bq,hA,by positivity,fun s ε hs hs1 hsr hse g h hg hh hge hM hstep => ?_⟩
  have hg0 : ∀ x ∈ K, 0 ≤ g x := fun x hx => (he0 x hx).trans (hge x hx)
  have hge0 : ∀ x ∈ K, 0 ≤ (g-e) x := fun x hx => sub_nonneg.mpr (hge x hx)
  have hv := hsf s ε hs hs1 hsr hse g h hg hh hg0 hM hstep
  have hw := hsq s ε hs hs1 hsr hse g h hg hh hg0 hM hstep
  have hl : moment K (operator (-c) f) g ≤ moment K (operator (-c) f) e + deficit K f q e A g := by
    have hx := moment_mono hk hf'.continuousOn hq.continuous.continuousOn (hg.continuousOn.sub he) hqf hge0
    change moment K (operator (-c) f) (g-e) ≤ moment K q (g-e) at hx
    rw [moment_sub_right hk hf'.continuousOn hg.continuousOn he] at hx
    have hy := mul_nonneg hA.le (moment_nonneg hk (fun x _ => hn x) hge0)
    unfold deficit
    linarith only [hx,hy]
  have hu : moment K (operator (-c) q) g ≤ |C| * |M| :=
    (moment_bound hk hq'.continuousOn hg.continuousOn
      (fun x hx => (le_abs_self _).trans ((hC x hx).trans (le_abs_self C))) hg0).trans
      (mul_le_mul_of_nonneg_left (hM.trans (le_abs_self M)) (abs_nonneg _))
  have hm' : A*moment K (operator (-c) f) g + moment K (operator (-c) q) g ≤ A*deficit K f q e A g - 3 := by
    linarith only [mul_le_mul_of_nonneg_left hl hA.le,hu,hA']
  have hr := mul_le_mul_of_nonneg_left hm' (show 0 ≤ s^2/4 by positivity)
  have ha := mul_le_mul_of_nonneg_left hv hA.le
  simp only [deficit,moment_sub_right hk hf.continuous.continuousOn hg.continuousOn he,
    moment_sub_right hk hq.continuous.continuousOn hg.continuousOn he,
    moment_sub_right hk hf.continuous.continuousOn hh.continuousOn he,
    moment_sub_right hk hq.continuous.continuousOn hh.continuousOn he] at hr ⊢
  linarith only [hr,ha,hw]

end
end ZilberPink.Energy.Dirichlet.Weighted
