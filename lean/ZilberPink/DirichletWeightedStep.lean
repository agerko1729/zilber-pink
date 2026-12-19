import ZilberPink.DirichletWeightedAdjoint

/-!
# Integrated error of a comparison step
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Set Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

def moment (K : Set ℂ) (f g : ℂ → ℝ) := ∫ x in K, f x * g x

variable {K : Set ℂ} {f g q e : ℂ → ℝ}

private theorem moment_add (hk : IsCompact K) (hf : ContinuousOn f K) (hq : ContinuousOn q K)
    (hg : ContinuousOn g K) : moment K (f+q) g = moment K f g + moment K q g := by
  simp only [moment,Pi.add_apply,add_mul]
  exact integral_add ((hf.mul hg).integrableOn_compact hk) ((hq.mul hg).integrableOn_compact hk)

theorem moment_sub_right (hk : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (he : ContinuousOn e K) : moment K f (g-e) = moment K f g - moment K f e := by
  simp only [moment,Pi.sub_apply,mul_sub]
  exact integral_sub ((hf.mul hg).integrableOn_compact hk) ((hf.mul he).integrableOn_compact hk)

theorem moment_comm (f g : ℂ → ℝ) (K : Set ℂ) : moment K f g = moment K g f := by
  simp only [moment,mul_comm]

theorem moment_mono (hk : IsCompact K) (hf : ContinuousOn f K) (hq : ContinuousOn q K)
    (hg : ContinuousOn g K) (h : ∀ x ∈ K, f x ≤ q x) (hn : ∀ x ∈ K, 0 ≤ g x) :
    moment K f g ≤ moment K q g :=
  setIntegral_mono_on ((hf.mul hg).integrableOn_compact hk) ((hq.mul hg).integrableOn_compact hk)
    hk.isClosed.measurableSet fun x hx => mul_le_mul_of_nonneg_right (h x hx) (hn x hx)

theorem moment_bound (hk : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {C : ℝ} (h : ∀ x ∈ K, f x ≤ C) (hn : ∀ x ∈ K, 0 ≤ g x) :
    moment K f g ≤ C * ∫ x in K, g x :=
  (moment_mono hk hf continuousOn_const hg h hn).trans_eq (integral_const_mul _ _)

theorem moment_nonneg (hk : IsCompact K) (hf : ∀ x ∈ K, 0 ≤ f x) (hg : ∀ x ∈ K, 0 ≤ g x) :
    0 ≤ moment K f g :=
  setIntegral_nonneg hk.isClosed.measurableSet fun x hx => mul_nonneg (hf x hx) (hg x hx)

theorem step_moment {c : ℂ} {M r : ℝ} (hk : IsCompact K)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (ht : cthickening r (tsupport f) ⊆ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s ε : ℝ), 0 ≤ s → s ≤ 1 → s ≤ r → s ≤ ε →
      ∀ g h : ℂ → ℝ, Continuous g → Continuous h → (∀ x ∈ K, 0 ≤ g x) → (∫ x in K, g x) ≤ M →
        (∀ x ∈ K, h x ≤ step c g (s,x) + s^2/4*ε) →
          moment K f h ≤ moment K f g + s^2/4 * (moment K (operator (-c) f) g + B*ε) := by
  obtain ⟨C,hC,hb⟩ := step_bound hk hf (-c)
  let B := 4*C*|M| + |∫ x in K, f x|
  refine ⟨B,by unfold B; positivity,fun s ε hs hs1 hsr hse g h hg hh hg0 hm hstep => ?_⟩
  let t := s^2/4
  let F := fun x => step (-c) f (s,x)
  let G := fun x => step c g (s,x)
  let a := fun x => t * operator (-c) f x
  have ha : ContinuousOn a K := continuousOn_const.mul (contDiff_operator hf _).continuous.continuousOn
  have hF : ContinuousOn F K := (step_continuous hf.continuous _ _).continuousOn
  have hG : ContinuousOn G K := (step_continuous hg _ _).continuousOn
  have hl : moment K f h ≤ moment K F g + t*ε*(∫ x in K, f x) := by
    rw [moment_comm f h]
    calc
      _ ≤ moment K (G + fun _ => t*ε) f := moment_mono hk hh.continuousOn
        (hG.add continuousOn_const) hf.continuous.continuousOn hstep (fun x _ => hn x)
      _ = _ := by
        rw [moment_add hk hG continuousOn_const hf.continuous.continuousOn,moment_comm G f,
          show moment K f G = moment K F g from set_adjoint hf.continuous hc hg c ⟨hs,hsr⟩ ht]
        simp only [moment,integral_const_mul]
  have hu : moment K F g ≤ moment K f g + t * moment K (operator (-c) f) g + C*s^3*(∫ x in K,g x) := by
    calc
      _ ≤ moment K (f + a + fun _ => C*s^3) g := by
        apply moment_mono hk hF ((hf.continuous.continuousOn.add ha).add continuousOn_const) hg.continuousOn _ hg0
        intro x hx
        have he := (abs_le.mp (hb s ⟨hs,hs1⟩ x hx)).2
        change step (-c) f (s,x) ≤ f x + (s^2/4)*operator (-c) f x + C*s^3
        linarith only [he]
      _ = _ := by
        rw [moment_add hk (hf.continuous.continuousOn.add ha) continuousOn_const hg.continuousOn,
          moment_add hk hf.continuous.continuousOn ha hg.continuousOn]
        simp only [moment,a,mul_assoc,integral_const_mul]
  have hε := hs.trans hse
  have h1 := mul_le_mul_of_nonneg_left (hm.trans (le_abs_self M)) (show 0 ≤ C*s^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hse (show 0 ≤ C*s^2*|M| by positivity)
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (∫ x in K, f x)) (show 0 ≤ t*ε by unfold t; positivity)
  unfold B
  unfold t at hl hu h3
  linarith only [hl,hu,h1,h2,h3]

end
end ZilberPink.Energy.Dirichlet.Weighted
