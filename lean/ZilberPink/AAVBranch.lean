import ZilberPink.AAVNormalize
import ZilberPink.AAVContinue
import ZilberPink.AAVNewton
import ZilberPink.AAETangent

/-!
# Continuing an analytic identity on the affine residue locus
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation MvPolynomial
open scoped Topology

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem tangentSpace_eq : ∀ᶠ a in (L : Filter ℕ), N.tangentSpace a = PrimeChart.zariskiTangent (N.prime a) (x a) := by
  filter_upwards [N.system.zero] with a ha
  change N.tangentSpace a = PrimeChart.zariskiTangent (N.chart a).prime (x a)
  rw [(N.chart a).zariskiTangent_eq ha]
  ext v
  exact ((N.chart a).tangent v).symm

theorem analytic_transfer (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)
    (hy : NegligibleNorm L u g (fun a => x a - y a)) {f : ℕ → Vec n → E}
    (ha : ∀ w : ℕ → Vec n, NegligibleNorm L u g (fun a => x a - w a) →
       ∀ᶠ a in (L : Filter ℕ), AnalyticAt ℂ (f a) (w a))
    (he : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a), w ∈ PrimeChart.locus (N.prime a) → f a w = 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (y a), N.delta a w ∈ N.tangentSpace a → f a w = 0 := by
  let R := fun a => 32 * dist (y a) (x a)
  have hR : NegligibleNorm L u g R :=
    NegligibleNorm.of_mul hu (ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := (32 : ℝ)))) hy
      (.of_forall fun a => by simp [R,dist_eq_norm,norm_sub_rev])
  have hA := eventually_ball_of_negligible (x := x) (P := fun a w => AnalyticAt ℂ (f a) w) hR ha
  filter_upwards [N.derivative_bound hu hm hg ((negligibleNorm_vec hu).mp hy),N.system.zero,hA,he]
    with a hd hz ha he
  apply near_analytic_fiber_zero (analytic_normalized _ _) hd (N.tangentSpace a) ha
  filter_upwards [(N.chart a).locus_iff hz,he] with w hw he h
  exact he (hw.mpr ((N.delta_iff hz w).mp h))

end ZilberPink.Precision.Locus.MaximalSystem
