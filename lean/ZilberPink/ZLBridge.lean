import ZilberPink.ZLNormalize
import ZilberPink.ZLBall

/-!
# An equation valid on an entire branch transfers to nearby representatives

There is no arithmetic restriction on the equation being transferred.
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation MvPolynomial
open scoped Topology

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}

theorem MaximalSystem.transfer (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)
    (hy : ∀ i, Negligible L u g (fun a => x a i - y a i)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q : JetRing n,
      (∀ᶠ w in 𝓝 (x a), (∀ i ∈ N.s, eval w (N.p a i) = 0) → eval w q = 0) →
      ∀ᶠ w in 𝓝 (y a), (∀ i ∈ N.s, eval w (N.p a i) = 0) → eval w q = 0 := by
  filter_upwards [N.derivative_bound hu hm hg hy,N.system.zero] with a hd hz q hq
  let A := atPoint (N.p a) (x a)
  let F := normalized (N.p a) (x a)
  let S := (free N.s).comap A.mulVecLin
  have he (w) : F w - F (x a) ∈ S ↔ ∀ i ∈ N.s, eval w (N.p a i) = 0 := by
    change A.mulVec (A⁻¹.mulVec (values (N.p a) w) - A⁻¹.mulVec (values (N.p a) (x a))) ∈ free N.s ↔ _
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (N.det a)),Matrix.one_mulVec,Matrix.one_mulVec]
    constructor
    · intro hv i hi
      exact (sub_eq_zero.mp (hv i hi)).trans (hz i hi)
    intro hv i hi
    exact sub_eq_zero.mpr ((hv i hi).trans (hz i hi).symm)
  have ha (w : Vec n) : AnalyticAt ℂ (fun z => eval z q) w :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
  have ht := near_fiber_zero (F := F) (analytic_normalized _ _) hd S ha
    (hq.mono fun w hw hh => hw ((he w).mp hh))
  exact ht.mono fun w hw hh => hw ((he w).mpr hh)

end ZilberPink.Precision.Locus
