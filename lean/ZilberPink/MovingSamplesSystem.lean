import ZilberPink.MovingSamplesShrink
import ZilberPink.MovingSamplesWindow

/-!
# Moving holomorphic solutions of an arithmetic linear system

The denominator and coefficients are low tests on the
ambient base chart. The denominator must survive restriction
to the sampled irreducible member.
-/

/-!
## Quantitative avoidance of poles on the entire sheet

The lower bound applies to a test only if that test does
not vanish identically on the sampled member.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

theorem low_poles (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) {F : ℕ → Finset (JetRing n)} (hF : LowHeightList L u F) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ F a, ∀ t ∈ W.region a,
      ‖eval (M.chart j (W.f a t)) q‖ ≤ Real.exp ((u a:ℝ)^s) ∧
        (q ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a:ℝ)^s)) < ‖eval (M.chart j (W.f a t)) q‖) := by
  have hr := negligible_fineRadius hu hk (2*W.dim+1)
  filter_upwards [hb.low_poles hu hm hF hr hs,W.spec] with a h hw q hq t ht
  apply h q hq _ (Metric.mem_ball.mpr ?_)
  have hv := (hw.2.1 _ ht).2.2.2
  exact hv.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (Real.exp_pos _))

theorem ratio_bound (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) {F : ℕ → Finset (JetRing n)} (hF : LowHeightList L u F) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ F a, ∀ p ∈ F a, p ∉ M.chartIdeal j (Z a : Set X) → ∀ t ∈ W.region a,
      let v := M.chart j (W.f a t)
      eval v p ≠ 0 ∧ ‖eval v q / eval v p‖ ≤ Real.exp (2 * (u a:ℝ)^s) := by
  filter_upwards [W.low_poles hb hu hm hk hF hs] with a h q hq p hp hn t ht
  have hl := (h _ hp _ ht).2 hn
  refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans hl),?_⟩
  rw [norm_div,two_mul,Real.exp_add]
  have hh := div_le_div₀ (Real.exp_pos _).le (h _ hq _ ht).1 (Real.exp_pos _) hl.le
  simpa only [Real.exp_neg,div_inv_eq_mul] using hh

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel

/-!
## Norm estimates for an affine linear comparison system
-/

namespace ZilberPink.Sampling

open Coordinates Filter Set Metric
noncomputable section

variable {n m d : ℕ} {D : Vec d →L[ℂ] Vec m} {J : Vec d →L[ℂ] Vec n}
    {C : Fin m → Fin (m+1) × Fin n → ℂ} {x : Vec m} {B K : ℝ}

theorem affine_derivative_bound (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hc : ∀ i j, ‖C i j‖ ≤ B) (hJ : ‖J‖ ≤ K)
    (h : ∀ v i, D v i = ∑ j, C i j * (Fin.cons 1 x : Vec (m+1)) j.1 * J v j.2) :
    ‖D‖ ≤ ((m:ℝ)+1)*n*K*B*(1+‖x‖) := by
  have he (i : Fin (m+1)) : ‖(Fin.cons 1 x : Vec (m+1)) i‖ ≤ 1+‖x‖ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    exact (norm_le_pi_norm x j).trans (le_add_of_nonneg_left zero_le_one)
  refine D.opNorm_le_bound (by positivity) fun v => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [h]
  calc
    _ ≤ ∑ j, ‖C i j * (Fin.cons 1 x : Vec (m+1)) j.1 * J v j.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (m+1) × Fin n, B * (1+‖x‖) * (K*‖v‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hc _ _) (he _) (norm_nonneg _) hb)
        ((norm_le_pi_norm (J v) j.2).trans ((J.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
                            nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; ring

theorem bound_inner_ball {c : Vec d} {R : ℝ} {f : Vec d → Vec m} (hr : 0 ≤ R)
    (hk : 0 ≤ K) (hsmall : K * R ≤ 1/2)
    (hf : ∀ t ∈ closedBall c R, DifferentiableAt ℂ f t ∧ ‖fderiv ℂ f t‖ ≤ K*(1+‖f t‖)) :
    ∀ t ∈ closedBall c R, ‖f t‖ ≤ 2*(1+‖f c‖) := by
  have hc := mem_closedBall_self (x := c) hr
  have hcont : ContinuousOn (fun t => ‖f t‖) (closedBall c R) :=
    fun t ht => (hf t ht).1.continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨c,hc⟩ hcont
  have hd : ∀ t ∈ closedBall c R, ‖fderiv ℂ f t‖ ≤ K*(1+‖f z‖) := fun t ht =>
    (hf t ht).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hm ht) _) hk)
  have he := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le (fun t ht => (hf t ht).1) hd hc hz
  have hr' : ‖z - c‖ ≤ R := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
  have hs := (mul_le_mul_of_nonneg_left hr' (show 0 ≤ K*(1+‖f z‖) by positivity)).trans
    (show K*(1+‖f z‖)*R ≤ (1+‖f z‖)/2 by
      rw [mul_right_comm]
      linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1+‖f z‖ by positivity)])
  exact fun t ht => (hm ht).trans (by linarith only [he,hs,norm_sub_norm_le (f z) (f c)])

end
end ZilberPink.Sampling

/-! ## Bounds for the moving solutions -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

open Metric

structure AffineSystem (W : M.SampleWindow L u κ j Z b) (m : ℕ) where
  q : ℕ → JetRing n
  C : ℕ → Fin m → Fin (m+1) × Fin n → JetRing n
  low_q : LowHeight L u q
  low_C : ∀ i k, LowHeight L u (fun a => C a i k)
  survives : ∀ᶠ a in (L : Filter ℕ), q a ∉ M.chartIdeal j (Z a : Set X)

namespace AffineSystem

variable {W} (D : W.AffineSystem m)

def Solves (G : ℕ → Vec W.dim → Vec m) : Prop :=
  ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧
    let f := M.chart j ∘ W.f a
    ∀ v i, eval (f t) (D.q a) * fderiv ℂ (G a) t v i =
      ∑ l, eval (f t) (D.C a i l) * (Fin.cons 1 (G a t) : Vec (m+1)) l.1 * fderiv ℂ f t v l.2

variable (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i)) (hk : h < κ)

include hb hu hm hk in
theorem estimates : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a,
    let v := M.chart j (W.f a t)
    eval v (D.q a) ≠ 0 ∧ ∀ i l, ‖eval v (D.C a i l) / eval v (D.q a)‖ ≤ Real.exp (2*fineScale u κ a) := by
  have hr := negligible_fineRadius hu hk (2*W.dim+1)
  have hq := hb.negligible_ball_bounds hu hm D.low_q hr hk
  have hp := eventually_all.mpr fun i => eventually_all.mpr fun k => hb.negligible_ball_bounds hu hm (D.low_C i k) hr hk
  filter_upwards [W.spec,D.survives,hq,hp] with a hw hD hq hp t ht
  have hv := (hw.2.1 _ ht).2.2.2
  have hv' := mem_ball.mpr (hv.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (show 0 < fineRadius u κ a from Real.exp_pos _)))
  have hl := (hq _ hv').2 hD
  refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans hl),fun i k => ?_⟩
  rw [norm_div,two_mul,Real.exp_add]
  have hh := div_le_div₀ (Real.exp_pos _).le (hp i k _ hv').1 (Real.exp_pos _) hl.le
  simpa only [fineScale,Real.exp_neg,div_inv_eq_mul] using hh

variable {G}

include hb hu hm hk in
theorem bound (hf : D.Solves G) : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ closedBall (W.center a) (fineRadius u κ a / 2),
    ‖G a t‖ ≤ 2 * (1 + ‖G a (W.center a)‖) := by
  let B : ℝ := (m+1)*n*(8*W.dim)
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [D.estimates hb hu hm hk,W.derivative,hf,fineRadius_le hu.2 (hu.1.trans_lt hk) 2 B] with a he hd hf hs
  let k := Real.exp (2*fineScale u κ a)
  let R := fineRadius u κ a
  have hk' : 0 < k := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  have hsmall : B * k * (R/2) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg] at hs
    have h' := mul_le_mul_of_nonneg_right hs hk'.le
    change B*R*k ≤ k⁻¹*k at h'
    rw [inv_mul_cancel₀ hk'.ne'] at h'
    linarith only [h']
  apply bound_inner_ball (half_pos hR).le (mul_nonneg hB hk'.le) hsmall
  intro t ht
  have ht' := closedBall_subset_ball (half_lt_self hR) ht
  let f := M.chart j ∘ W.f a
  let c := fun i l => eval (f t) (D.C a i l) / eval (f t) (D.q a)
  obtain ⟨hq,hc⟩ := he _ ht'
  obtain ⟨ha,h⟩ := hf _ ht'
  refine ⟨ha.differentiableAt,affine_derivative_bound (C := c) hk'.le (by positivity) hc (hd _ ht) ?_⟩
  intro v i
  unfold c
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  apply (eq_div_iff hq).mpr
  rw [mul_comm]
  exact h v i

end AffineSystem
end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
