import ZilberPink.MovingSamplesConnection
import ZilberPink.MovingSamplesData

/-!
# Building a comparison graph from a linear differential system

Only the value at the center is required to have exponential
size. The smaller sheet retains a full fine-radius ball.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

variable {W : M.SampleWindow I u κ j Z b} {m e : ℕ} {h : ℝ}

open Sampling

omit [IrreducibleSpace X] in
private theorem absorb (k : ℕ) (hk : 4 ≤ k) (e : ℕ) : 2 * (1 + graphBound k e) ≤ graphBound k (e+1) := by
  have h₁ := graphBound_one k e
  have h₂ : 2 ≤ graphBound k e := by
    have hp : 1 ≤ (k:ℝ)^e := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    unfold graphBound
    linarith only [hp,Real.add_one_le_exp ((k:ℝ)^e)]
  rw [← graphBound_pow]
  refine (show 2 * (1 + graphBound k e) ≤ graphBound k e ^ 3 from ?_).trans
    (pow_le_pow_right₀ h₁ (by omega))
  have ht : 4 ≤ graphBound k e ^ 2 := by nlinarith only [h₂]
  rw [pow_succ]
  linarith only [h₁,mul_le_mul_of_nonneg_right ht (zero_le_one.trans h₁)]

def linearWindow (hb : M.BaseSamples I u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ i, Moderate I u h (fun a => M.chart j (b a) i)) (hk : h < κ) (hg : κ < g)
    (D : W.AffineSystem m) (idx : Fin n ↪ Fin m) (S : Fin r × Fin r → MvPolynomial (Fin m) ℤ)
    (G : ℕ → Vec W.dim → Vec m) (hG : D.Solves G)
    (hp : ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ W.region a, G a t ∘ idx = M.chart j (W.f a t))
    (hc : ∀ᶠ a in (I : Filter ℕ), ‖G a (W.center a)‖ ≤ graphBound (u a) e) :
    V.WindowGraph (W.shrink hu.2 (hu.1.trans_lt hk) hg) where
  m := m
  l := m
  e := e+1
  G := G
  idx := idx
  A := D.rows idx
  low := D.low_rows idx hu.2
  S := S
  spec := by
    filter_upwards [hp,hG,hc,D.bound hb hu hm hk hG,D.horizontal idx hG hp,
      eventually_inner hu.2 (hu.1.trans_lt hk) hg,hu.2.eventually (eventually_ge_atTop 4)]
      with a hp hG hc hbound hhor hsize hu' t ht
    change t ∈ Metric.ball (W.center a) (fineRadius u g a) at ht
    have ht' : t ∈ Metric.closedBall (W.center a) (fineRadius u κ a / 2) :=
      Metric.mem_closedBall.mpr (by linarith only [hsize,Metric.mem_ball.mp ht])
    have ht'' : t ∈ W.region a := Metric.closedBall_subset_ball (half_lt_self (Real.exp_pos _)) ht'
    refine ⟨(hG _ ht'').1,?_,fun _ => hp _ ht'',hhor _ ht''⟩
    exact (hbound _ ht').trans ((show 2*(1+‖G a (W.center a)‖) ≤ 2*(1+graphBound (u a) e) by
      linarith only [hc]).trans (absorb _ hu' _))

end
end ZilberPink.Coordinates.Variation
