import ZilberPink.ArcResolutionInput
import ZilberPink.PeriodCornerScale
import ZilberPink.LiftBranchThreshold
import ZilberPink.SingleGraph

/-!
# Reducing a torus germ to a unit punctured cube
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

theorem back_torus {r : ℝ} (hr : 0 < r) (t : Vec n) : back 0 r t ∈ torus n ↔ t ∈ torus n := by
  simp [torus,back,Complex.ofReal_ne_zero.mpr hr.ne']

theorem radius_torus (h : S ∈ 𝓝[torus n] 0) :
    ∃ r : ℝ, 0 < r ∧ MapsTo (around 0 r) (PuncturedCube.region n) S ∧
      ∀ᶠ t in 𝓝[torus n] 0, back 0 r t ∈ PuncturedCube.region n := by
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨r,hr,fun t ht => ?_,?_⟩
  · apply hm
    · rw [mem_ball_zero_iff,around,zero_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ((region_subset_box univ ht).1)) hr
    intro i
    simpa [around] using mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (ht i).1
  have ht : Tendsto (back (0:Vec n) r) (𝓝[torus n] 0) (𝓝 0) := by
    simpa only [back_self] using (analytic_back (0:Vec n) 0 r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one),self_mem_nhdsWithin] with t ht hu i
  exact ⟨(back_torus hr t).mpr hu i,(pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp ht) i⟩

theorem generic_fill {L : Ultrafilter (Vec n)} (hl : (L : Filter _) ≤ generic (0 : Vec n))
    {R : Vec n → Prop} (he : ∀ᶠ t in (L : Filter _), R t) {r : ℝ} (hr : 0 < r)
    (hz : ZerosAt {t | t ∉ Resolution.toric n ∨ R (around 0 r t)} 0) :
    ∀ᶠ t in 𝓝[torus n] 0, R t := by
  let A := {t | t ∉ torus n ∨ R t}
  have hh : ZerosAt A 0 := (hz.preimage (analytic_back 0 0 r) (back_self ..)).congr
    (Eventually.of_forall fun t => by
      change (back 0 r t ∉ torus n ∨ R (around 0 r (back 0 r t))) ↔ t ∉ torus n ∨ R t
      rw [around_back _ _ hr,back_torus hr])
  have hu : A ∈ generic (0 : Vec n) := by
    rcases hh.constructible.generic_dichotomy with h|h
    · exact h
    obtain ⟨t,ht,ht'⟩ := (he.and (show ∀ᶠ t in (L : Filter _), t ∉ A from hl h)).exists
    exact (ht' (Or.inr ht)).elim
  filter_upwards [nhdsWithin_le_nhds (hh.mem_nhds_of_generic hu),self_mem_nhdsWithin] with t ht hm
  exact ht.resolve_left (not_not.mpr hm)

end ArcResolution
end
end ZilberPink.Coordinates
