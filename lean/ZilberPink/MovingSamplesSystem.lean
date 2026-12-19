import ZilberPink.MovingSamplesShrink
import ZilberPink.MovingSamplesAvoid
import ZilberPink.MovingSamplesODE

/-!
# Moving holomorphic solutions of an arithmetic linear system

The denominator and coefficients are low tests on the
ambient base chart. The denominator must survive restriction
to the sampled irreducible member.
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
