import ZilberPink.CollisionGrowth

/-! # The product of divisor equations absorbs the scalar weights -/

namespace ZilberPink.Coordinates.HodgeMinors.Relative

open Filter Set Matrix WeightedDisk
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r k : ℕ}
    {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H U : E → Mat r} {e : Rows r k}
    {g : E → ℂ} {b : E} {n : ℕ}

def scalar (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H U : E → Mat r) (e i j : Rows r k) (c : ℂ) (x : E) :=
  ‖minor e H U x i - c * minor e H U x j‖^2 / denominator w a Q e H x

theorem EndData.absorbs_zero (h : EndData w a Q H U g b n) (he : Select a p e) (i j : Rows r k) (m : ℕ) :
    ∀ᶠ x in 𝓝 (0:E), g x = 0 → ∀ c : ℂ, ContinuousAt (fun y => scalar w a Q H U e i j c y ^ m * ‖g y‖) x := by
  obtain ⟨A,hA,hg⟩ := h.moderate
  filter_upwards [hg (3*k*m),h.regular.eventually_nhds,hA.eventually_nhds] with x hg hr hA hx c
  let C := ((Fintype.card (Rows r k):ℝ) * (1+‖c‖))^2
  have ht := ((hg hx).tendsto.const_mul (C^m))
  simp only [hx,norm_zero,mul_zero] at ht
  have hb : ∀ᶠ y in 𝓝 x, g y ≠ 0 → 0 ≤ scalar w a Q H U e i j c y ∧
      scalar w a Q H U e i j c y ≤ C * A y^(3*k) := by
    filter_upwards [hr,hA] with y hy hA hn
    obtain ⟨hh,_,_⟩ := hy hn
    obtain ⟨ha,hb,hc⟩ := hA hn
    exact ⟨div_nonneg (sq_nonneg _) (he.wedge_pos hh).le,
      test_bound (H := fun _ => H y) (U := fun _ => U y) (x := 0) he hh ha hb hc i j c⟩
  unfold ContinuousAt
  simp only [hx,norm_zero,mul_zero]
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hb] with y hy
    by_cases hz : g y = 0
    · simp [hz]
    exact mul_nonneg (pow_nonneg (hy hz).1 _) (norm_nonneg _)
  filter_upwards [hb] with y hy
  by_cases hz : g y = 0
  · simp [hz]
  have hh := pow_le_pow_left₀ (hy hz).1 (hy hz).2 m
  rw [mul_pow,← pow_mul (A y)] at hh
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem EndData.absorbs (h : EndData w a Q H U g b n) (he : Select a p e) (i j : Rows r k) :
    ∀ᶠ v in 𝓝 (0:(ℂ × E) × ℂ), Absorbs (relativeTest (minor e H U) (denominator w a Q e H) b i j)
      (relativeFactor g b) (n+1) v.1 v.2 := by
  let X := fun y : (ℂ × E) × ℂ => y.1.2 + y.2 • b
  have hx : Continuous X := by unfold X; fun_prop
  have hx' : Tendsto X (𝓝 0) (𝓝 0) := by simpa [X] using hx.tendsto 0
  have hb : Tendsto (fun y : (ℂ × E) × ℂ => (y.1.2,y.2)) (𝓝 0) (𝓝 0) :=
    (continuousAt_fst.snd).prodMk continuousAt_snd
  filter_upwards [hx'.eventually h.divisor.eventually_analyticAt,hx'.eventually h.regular,
    hx'.eventually (h.absorbs_zero he i j (n+1)),hb.eventually h.branch] with v hg hr ha hb
  let L := fun u : ℂ => v.1.2 + u • b
  have hL : AnalyticAt ℂ L v.2 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hf := hg.comp_of_eq hL rfl
  have ht (hn : g (X v) ≠ 0) : ContinuousAt (fun u =>
      (relativeTest (minor e H U) (denominator w a Q e H) b i j u)^(n+1) * ‖relativeFactor g b u‖) v := by
    have h₁ := ((hr hn).2.2.presented he).continuous (p := v) i j
    exact (h₁.pow _).mul (hg.continuousAt.comp hx.continuousAt).norm
  refine ⟨hf,?_,ht,fun hn => (hb hn).test he i j v.1.1,fun hn => (hb hn).test_pow he i j v.1.1 _⟩
  by_cases hn : g (X v) = 0
  · exact (ha hn v.1.1).comp_of_eq hL.continuousAt rfl
  exact (ht hn).comp_of_eq (f := fun t => (v.1,t)) (continuousAt_const.prodMk continuousAt_id) rfl

end
end ZilberPink.Coordinates.HodgeMinors.Relative
