import ZilberPink.PeriodCornerRelative
import ZilberPink.ResolutionDifference

/-!
# Normalizing a holomorphic chart over a locally closed analytic set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {F : Ultrafilter (Vec n)} {T : Set (Vec n)}

theorem exists_box (hF : (F : Filter _) ≤ 𝓝 x) (hs : ZerosAt S x) (ht : ZerosAt T x) (hm : S \ T ∈ F) :
    ∃ (d : ℕ) (I : Set (Fin d)) (g : Vec d → Vec n), AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
      g 0 = x ∧ (F : Filter _) ≤ Filter.map g (𝓝 0) ∧
      ∀ u ∈ Metric.ball 0 1, g u ∈ S \ T ↔ u ∈ corners I := by
  obtain ⟨d,g,b,_,hg,hg₀,hl,he⟩ := Resolution.exists_difference_lift hF hs ht hm
  let I := {i | b i ≠ 0}
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  let a := (r : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let p := fun t : Vec d => a • t
  have hp (t : Vec d) (ht : t ∈ Metric.ball 0 1) : p t ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff,show p t = (r:ℂ) • t from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ht) hr
  have han (t) : AnalyticAt ℂ p t := analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_id i)
  refine ⟨d,I,g ∘ p,fun u h => (hu (hp u h)).1.comp (han u),by simp [p,hg₀],?_,?_⟩
  · have hi : Tendsto (fun t : Vec d => a⁻¹ • t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : Vec d => a⁻¹ • t) by fun_prop).tendsto 0
    refine hl.trans (fun U hU => ?_)
    change ∀ᶠ u in 𝓝 0, g u ∈ U
    simpa [p,ha] using hi.eventually (show ∀ᶠ u in 𝓝 0, g (p u) ∈ U from hU)
  intro u h
  exact ((hu (hp u h)).2).trans (by simp [corners,p,I,ha])

end ArcResolution
end
end ZilberPink.Coordinates
