import ZilberPink.CauchyJetPatch
import ZilberPink.CauchyJetRead

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
open scoped Matrix.Norms.L2Operator
namespace Patch
variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} {p q : ℂ}
    {A B : ℂ → Matrix I I ℂ} {r M R : ℝ} (H : Patch p q A B r M)
    (hR : 1 ≤ R) (hr : 2*r ≤ R) (hu : (r/4)⁻¹ ≤ R) (v : Modes I d → ℂ)
include H hR hr hu

private theorem norm_first : ‖eu (H.first v)‖ ≤ M*(2*R)^(2*d)*‖eu v‖ := by
  have hp := H.pos
  have hm := H.nonneg
  have hb : DiskBound (fun z => eu ((A z).mulVec (polynomial v z))) (r/2) (M*((2*R)^d*‖eu v‖)) := by
    refine ⟨by positivity,fun z hz => analytic_eu (analytic_mulVec (H.analyticA z hz) (polynomial_at v z)),?_⟩
    intro z hz
    refine ((A z).l2_opNorm_mulVec (eu (polynomial v z))).trans ?_
    exact mul_le_mul (H.boundA z hz) (polynomial_bound hR v (by linarith)) (norm_nonneg _) hm
  have hh : (r/2)⁻¹ ≤ R := (inv_anti₀ (show 0 < r/4 by positivity) (by linarith)).trans hu
  refine (read_bound hb hR hh d).trans_eq ?_
  rw [two_mul d,pow_add]
  ring

private theorem second_bound : DiskBound (fun z => eu (H.second v z)) r (M^2*(2*R)^(3*d)*‖eu v‖) := by
  have hp := H.pos
  have hm := H.nonneg
  refine ⟨hp,fun z hz => analytic_eu (H.second_analytic v z hz),fun z hz => ?_⟩
  have hs : ‖q-p+z‖ ≤ R := by
    have ht := norm_add_le (q-p) z
    rw [norm_sub_rev q p] at ht
    linarith [H.close]
  refine ((B z).l2_opNorm_mulVec (eu (polynomial (H.first v) (q-p+z)))).trans ?_
  calc
    _ ≤ M*((2*R)^d*‖eu (H.first v)‖) :=
      mul_le_mul (H.boundB z hz) (polynomial_bound hR _ hs) (norm_nonneg _) hm
    _ ≤ M*((2*R)^d*(M*(2*R)^(2*d)*‖eu v‖)) := by
      gcongr
      exact H.norm_first hR hr hu v
    _ = _ := by rw [show 3*d = d+2*d by omega,pow_add];ring

private theorem error_bound (l : ℕ) : DiskBound (fun t => eu (H.error v l t))
    (r/4) (2*(M^2*(2*R)^(3*d)*‖eu v‖)*(1/2:ℝ)^l) := by
  have hp := H.pos
  have hb := H.second_bound hR hr hu v
  have hg (z) (hz : ‖z‖ ≤ r/4) : ‖p-q+z‖ ≤ r/2 := by linarith [norm_add_le (p-q) z,H.close]
  refine ⟨by positivity,fun z hz => ?_,fun z hz => ?_⟩
  · have h₁ := hb.analytic (p-q+z) ((hg z hz).trans (by linarith))
    have h₂ : AnalyticAt ℂ (fun t : ℂ => p-q+t) z := analyticAt_const.add analyticAt_id
    exact (h₁.comp h₂).sub (analytic_eu (poly_analytic (read l (H.second v)) (p-q) z))
  change ‖eu (H.second v _) - eu (polynomial (read l (H.second v)) _)‖ ≤ _
  rw [polynomial_read (hb.analytic 0 (by simpa using hp.le))]
  exact hb.tail (hg z hz) l

/-- The radius parameter R bounds both twice the disk radius and
four times its reciprocal. The estimate is independent of the size of I. -/
theorem norm_error (l : ℕ) :
    ‖eu (v - (transport p q (jets A) (jets B) d l).mulVec v)‖ ≤
      (2*M^2*(2*R)^(4*d)*(1/2:ℝ)^l) * ‖eu v‖ := by
  rw [← H.error_read]
  refine (read_bound (H.error_bound hR hr hu v l) hR hu d).trans_eq ?_
  rw [show 4*d = d+3*d by omega,pow_add]
  ring

end Patch
end
end ZilberPink.CauchyJet
