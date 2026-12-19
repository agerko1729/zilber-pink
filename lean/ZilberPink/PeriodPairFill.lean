import ZilberPink.PeriodPairPower
import ZilberPink.PeriodCornerScale

/-!
# A punctured auxiliary disk approaching a prescribed face
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

open JointCusp HalfplaneProduct

variable {A : Vec k → Vec n} (J : Set (Fin n))

def fillFace (A : Vec k → Vec n) (t : Vec (k+1)) : Vec n := by
  classical
  exact fun i => if i ∈ J then t 0 else A (Fin.tail t) i

theorem tail_region {t : Vec (k+1)} (ht : t ∈ PuncturedCube.region (k+1)) :
    Fin.tail t ∈ PuncturedCube.region k := fun i => ht i.succ

theorem analytic_fillFace {t : Vec (k+1)} (ha : AnalyticAt ℂ A (Fin.tail t)) :
    AnalyticAt ℂ (fillFace J A) t := by
  classical
  have ht : AnalyticAt ℂ (Fin.tail : Vec (k+1) → Vec k) t :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id i.succ
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases h : i ∈ J
  · simpa only [fillFace,if_pos h,id_eq] using (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := t)) 0)
  simpa only [fillFace,if_neg h,comp_def] using analyticAt_pi_iff.mp (ha.comp ht) i

variable (h : ∀ t ∈ PuncturedCube.region k, A t ∈ Metric.ball 0 1 ∧ ∀ i, A t i = 0 ↔ i ∈ J)
include h

theorem fillFace_mem {t : Vec (k+1)} (ht : t ∈ PuncturedCube.region (k+1)) :
    fillFace J A t ∈ box univ := by
  classical
  obtain ⟨hb,he⟩ := h _ (tail_region ht)
  apply region_subset_box
  intro i
  by_cases hi : i ∈ J
  · simpa only [fillFace,if_pos hi] using ht 0
  simp only [fillFace,if_neg hi]
  exact ⟨mt (he i).mp hi,(pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hb) i⟩

theorem fillFace_tendsto (m : ℕ) (hm : 0 < m) (t : Vec k) (ht : t ∈ upper k) :
    Tendsto (fillFace J A ∘ wallRay m t) atTop (𝓝[box univ] (A (down t))) := by
  classical
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_), (eventually_gt_atTop (0:ℝ)).mono
    fun _ hy => fillFace_mem J h (wallRay_mem hm ht hy)⟩
  by_cases hi : i ∈ J
  · rw [((h _ (down_mem ht)).2 i).mpr hi]
    simpa [comp_def,fillFace,wallRay,hi,hm.ne'] using Wall.radial_zero.pow m
  simp [fillFace,wallRay,hi]

end ArcResolution
end
end ZilberPink.Coordinates
