import ZilberPink.ReadingRefinement
import ZilberPink.VolumeTangentComparison

/-!
# Measured discrepancy persists for actual gates with the stated order estimate
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Matrix Trace Transport
namespace ReadingPlanes
variable {W D X : Type} [Group W] [Fintype D] [DecidableEq D] [MetricSpace X]
  {t s : ℕ} {e : D} (R : ReadingPlanes (Labels D t s) X)
  {P Q : Pointed W D ℤ_[2]} {a : W} {c : ℤ}

theorem reference_lower (hr : R.ShearBound) (hc : coefficient P e a = c)
    (hs : 1 ≤ s) (hst : s ≤ t) (hne : coefficient Q e a ≠ coefficient P e a)
    (hv : (coefficient Q e a - coefficient P e a).valuation = t) :
    (3/2:ℝ)*s*Real.log 2 - 24*Real.log (c.natAbs+1 : ℕ) ≤
      dist (R.ray upperLabels) (R.ray (readShear (red (t+s) ∘ (Q.row ᵥ* Q.P a))))^2 := by
  have h := (R.measured e hr).lower hc hs hst hne hv
  change _ ≤ 2 * (dist (R.ray upperLabels) (R.ray (readShear (red (t+s) ∘ (Q.row ᵥ* Q.P a))))^2 / 2) at h
  linarith only [h]

variable {Y : Type} [Lattice Y] (V : Volume Y) {u : Y → X} (hd : DenseRange u)
    (hu : ∀ a b, dist (u a) (u b)^2 = V.E a b) (b : Y)
include hd hu

theorem perturbed_lower (hr : R.ShearBound) (hc : coefficient P e a = c)
    (hs : 1 ≤ s) (hst : s ≤ t) (hne : coefficient Q e a ≠ coefficient P e a)
    (hv : (coefficient Q e a - coefficient P e a).valuation = t)
    (hb : R.a = u b) (f g : X → X) (ha : V.GatePair (u := u) b f g)
    (hg : g (R.read upperLabels) = R.read (readShear (red (t+s) ∘ (Q.row ᵥ* Q.P a)))) :
    (3/2:ℝ)*s*Real.log 2 - 24*Real.log (c.natAbs+1 : ℕ) ≤
      dist (R.read upperLabels) (f (R.read upperLabels))^2 := by
  have hi : V.GatePair (u := u) b id id := ⟨isometry_id,isometry_id,rfl,1,one_pos,fun _ _ => rfl⟩
  have h := V.ideal_le_actual hd hu R.H b hi ha (R.read upperLabels) (R.read upperLabels)
  rw [hg,← hb] at h
  exact (R.reference_lower hr hc hs hst hne hv).trans (pow_le_pow_left₀ dist_nonneg h 2)

end ReadingPlanes

end
end ZilberPink.Entropy
