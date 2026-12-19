import ZilberPink.GramRadiusNested
import ZilberPink.GramVolumeField

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian MeasureTheory GramVolume Metric
open scoped ComplexOrder
variable {Ω G : Type} [TopologicalSpace Ω] [Group G] {C : FlatCover G Ω} {r : ℕ}
    {ρ : G →* Mat r} (H : FlatMetric C ρ)

def potential (B : Mat r) (x : Ω) := logdet (H.value x+B)

/-- The same oscillation bound for every lift and every constant
positive semidefinite test matrix. -/
def Control (D : Disk) (k : ℕ) (c : ℝ) : Prop :=
  ∀ (L : DiskLift C.proj D) (B : Mat r), B.PosSemidef → ∀ z ∈ (shrink D k).region,
    |potential H B (L.lift z)-potential H B (L.lift D.center)| ≤ c

theorem mean_control {D : Disk} (L : DiskLift C.proj D) (hi : IntegrableOn H.baseDensity C.base)
    {k : ℕ} {c : ℝ} (h : Control H D k c) {B : Mat r} (hB : B.PosSemidef) :
    |mean D (potential H B ∘ L.lift) - potential H B (L.lift D.center)| ≤
      64*Real.sqrt ((k+1)*(r*H.total C.base))+c := by
  obtain ⟨P,hP⟩ := H.exists_chart L
  let f := fun z => logdet (P.H z+B)
  let g := fun z => Real.sqrt (r*density P.H z)
  have hf (z : ℂ) (hz : z ∈ D.region) : ContDiffAt ℝ 1 f z ∧ ‖fderiv ℝ f z‖ ≤ g z :=
    gradient (P.smooth z (hP.disk.symm ▸ hz)) (P.pos z (hP.disk.symm ▸ hz)) hB
  have hg : ContinuousOn g D.region := by
    intro z hz
    rw [← hP.disk] at hz
    exact (continuousAt_const.mul (density_continuous (P.pos z hz) (P.smooth z hz))).sqrt.continuousWithinAt
  have hn := nested D (fun z hz => (hf z hz).1.differentiableAt one_ne_zero) hg (fun z hz => (hf z hz).2) k
  have hbase := (⟨D,L⟩ : GramField.Patch C.proj).base
  have he : (∫ x in D.region, g x ^ 2) ≤ r * H.total C.base := by
    refine (setIntegral_congr_fun D.measurable fun z hz =>
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) (density_nonneg (P.pos z (hP.disk.symm ▸ hz))))).trans_le ?_
    rw [integral_const_mul,← hP.disk]
    change r*P.energy ≤ _
    rw [hP.energy]
    exact mul_le_mul_of_nonneg_left (H.total_mono hi hbase) (Nat.cast_nonneg _)
  have hm : |mean D f - mean (shrink D k) f| ≤ 64*Real.sqrt ((k+1)*(r*H.total C.base)) :=
    hn.trans (by gcongr)
  have hu (z : ℂ) (hz : z ∈ D.region) : f z = potential H B (L.lift z) :=
    congrArg (fun a => logdet (a+B)) (hP.values z hz)
  have hh : |mean (shrink D k) f - potential H B (L.lift D.center)| ≤ c := by
    refine mean_oscillation ((shrink D k).integrable fun z hz => (hf z (shrink_subset D k hz)).1.continuousAt.continuousWithinAt)
      ((shrink D k).carried.mono fun z hz => ?_)
    rw [hu z (shrink_subset D k hz)]
    exact h L B hB z hz
  have ha : mean D f = mean D (potential H B ∘ L.lift) := integral_congr_ae (D.carried.mono hu)
  rw [← ha]
  exact (abs_sub_le _ (mean (shrink D k) f) _).trans (add_le_add hm hh)

end
end ZilberPink.GramRadius
