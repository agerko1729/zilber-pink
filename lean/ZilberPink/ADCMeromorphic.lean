import ZilberPink.ACXLogFrame
import ZilberPink.RootProductBound
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Meromorphic roots in one complex variable

A single-valued holomorphic branch integral over meromorphic
coordinates has at most a pole.
-/

namespace ZilberPink.Fuchsian

open Filter Set Coordinates PrimeChart
open scoped Topology

variable {p : ℂ}

theorem PowerBoundAt.meromorphicAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (h : PowerBoundAt f p) (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z) :
    MeromorphicAt f p := by
  obtain ⟨n,C,hC⟩ := h
  let W := {z | z ≠ p → DifferentiableAt ℂ f z ∧ ‖z-p‖^n * ‖f z‖ ≤ C}
  have hW : W ∈ 𝓝 p := eventually_nhdsWithin_iff.mp (hd.and hC)
  let g := fun z => (z-p)^n • f z
  have ha : DifferentiableOn ℂ g (W \ {p}) := fun z hz =>
    (((differentiableAt_id.sub_const p).pow n).smul (hz.1 hz.2).1).differentiableWithinAt
  have hb : BddAbove ((norm ∘ g) '' (W \ {p})) := by
    refine ⟨C,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    simpa only [Function.comp_apply,g,norm_smul,norm_pow] using (hz.1 hz.2).2
  have he := (Complex.differentiableOn_update_limUnder_of_bddAbove hW ha hb).analyticAt hW
  have hs : AnalyticAt ℂ (fun z => z-p) p := analyticAt_id.sub analyticAt_const
  refine ⟨n+1,(hs.fun_smul he).congr (.of_forall fun z => ?_)⟩
  by_cases hz : z = p
  · simp [hz]
  simp only [Function.update_of_ne hz,pow_succ',mul_smul,g]

theorem meromorphicAt_of_monic {d : ℕ} {q : Polynomial (Pol d)} (hm : q.Monic) {g : ℂ → Vec d}
    (hg : MeromorphicAt g p) {f : ℂ → ℂ} (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z)
    (he : ∀ᶠ z in 𝓝[≠] p, q.eval₂ (MvPolynomial.eval (g z)) (f z) = 0) : MeromorphicAt f p := by
  obtain ⟨C,hC,m,hb⟩ := specialized_roots_bound hm
  obtain ⟨n,K,hK⟩ := powerBoundAt_of_meromorphic hg
  refine PowerBoundAt.meromorphicAt ?_ hd
  refine ⟨n*m,C*(1+K)^m,?_⟩
  have hu : ∀ᶠ z in 𝓝 p, ‖z-p‖ < 1 :=
    (continuousAt_id.sub continuousAt_const).norm.eventually_lt_const (by simp)
  filter_upwards [he,hK,hu.filter_mono nhdsWithin_le_nhds] with z hz hk hu
  have ht : ‖z-p‖^n * (1+‖g z‖) ≤ 1+K := by
    rw [mul_add,mul_one]
    exact add_le_add (pow_le_one₀ (norm_nonneg _) hu.le) hk
  calc
    _ ≤ ‖z-p‖^(n*m) * (C * (1+‖g z‖)^m) := mul_le_mul_of_nonneg_left (hb _ _ hz) (by positivity)
    _ = C * (‖z-p‖^n * (1+‖g z‖))^m := by rw [pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht m) hC.le

end ZilberPink.Fuchsian
