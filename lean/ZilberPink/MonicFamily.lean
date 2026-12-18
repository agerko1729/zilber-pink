import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.NearbyRoots

/-!
# Roots of monic polynomial families

Every root persists near its initial value, including a multiple
root. All the roots over a neighborhood lie in one compact disk.
-/

namespace ZilberPink.PrimeChart

open Filter
open scoped Topology NNReal

variable {d : ℕ} {f : Polynomial (MvPolynomial (Fin d) ℂ)}

theorem roots_near (hm : f.Monic) {t : Fin d → ℂ} {z : ℂ}
    (hz : f.eval₂ (MvPolynomial.eval t) z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ v in 𝓝 t, ∃ w ∈ U, f.eval₂ (MvPolynomial.eval v) w = 0 := by
  have h := Specialization.nearby_root (H := MvPolynomial.eval)
    (fun p => p.continuous_eval.continuousAt) f (by simp [hm.leadingCoeff]) hz hU
  exact h.mono fun _ hv => hv.2

theorem roots_bounded_near (hm : f.Monic) (t : Fin d → ℂ) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ v in 𝓝 t, ∀ w, f.eval₂ (MvPolynomial.eval v) w = 0 → w ∈ K := by
  let S := Finset.range f.natDegree
  let a := fun v i => ‖MvPolynomial.eval v (f.coeff i)‖₊
  let C := S.sup (a t) + 1
  have h : ∀ᶠ v in 𝓝 t, ∀ i ∈ S, a v i < C := by
    apply (eventually_all_finset S).mpr
    intro i hi
    have ht : a t i < C := lt_of_le_of_lt (Finset.le_sup hi) (lt_add_one _)
    exact (f.coeff i).continuous_eval.nnnorm.continuousAt.eventually_lt continuousAt_const ht
  refine ⟨Metric.closedBall 0 ((C + 1 : ℝ≥0) : ℝ), isCompact_closedBall _ _, ?_⟩
  filter_upwards [h] with v hv w hw
  let p := f.map (MvPolynomial.eval v)
  have hp : p.Monic := hm.map _
  have hd : p.natDegree = f.natDegree := hm.natDegree_map _
  have hb : p.cauchyBound ≤ C + 1 := by
    rw [Polynomial.cauchyBound, hd, hp.leadingCoeff, nnnorm_one, div_one]
    apply add_le_add_left
    exact Finset.sup_le fun i hi => by simpa only [p, Polynomial.coeff_map] using (hv i hi).le
  have hr : p.IsRoot w := by rwa [Polynomial.eval₂_eq_eval_map] at hw
  have hw' := (hr.norm_lt_cauchyBound hp.ne_zero).le.trans hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hw'

end ZilberPink.PrimeChart
