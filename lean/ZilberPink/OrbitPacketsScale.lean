import ZilberPink.DiskFineReturns

/-!
# Restricting a lifted chart to an adaptive depth
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R r : ℝ} {b : ℕ}

def depthRadius (k : ℝ) := Real.exp (-k*Real.log k)

theorem depthRadius_anti {t k : ℝ} (ht : 1 ≤ t) (h : t ≤ k) : depthRadius k ≤ depthRadius t := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul h (Real.log_le_log (by linarith) h) (Real.log_nonneg ht) (by linarith)

def FineSheet.restrict (F : N.FineSheet a j R) (hr : 0 < r) (hR : r ≤ R) : N.FineSheet a j r where
  pos := hr
  lift := F.lift
  center := F.center
  analytic := fun t ht => F.analytic t (ball_subset_ball hR ht)
  projects := fun t ht => F.projects t (ball_subset_ball hR ht)
  equations := fun t ht => F.equations t (ball_subset_ball hR ht)
  lipschitz := fun t ht v hv => F.lipschitz t (ball_subset_ball hR ht) v (ball_subset_ball hR hv)
  recovers := fun t ht => F.recovers t (ball_subset_ball (by gcongr) ht)

theorem RelativeLift.restrict (h : N.RelativeLift a j R b) (hr : r ≤ R) : N.RelativeLift a j r b :=
  fun E _ v hv hw => h E v hv (ball_subset_ball hr hw)

theorem depth_nonempty {d : ℕ} (y : Vec d) (k : ℝ) {p : DiskObstruction.ZPoly d} (hp : p ≠ 0) :
    (ball y (depthRadius k) ∩ principal p).Nonempty := by
  have hi : Function.Injective (DiskObstruction.cast d) :=
    MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have he : DiskObstruction.cast d p ≠ 0 := fun hh => hp (hi (hh.trans (map_zero _).symm))
  obtain ⟨v,hv,hw⟩ := ((PrimeChart.frequently_eval_ne he y).and_eventually
    (ball_mem_nhds y (show 0 < depthRadius k from Real.exp_pos _))).exists
  exact ⟨v,hw,hv⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
