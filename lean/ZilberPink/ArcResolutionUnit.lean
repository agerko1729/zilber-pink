import ZilberPink.ArcResolutionTest

/-!
# Normalizing a punctured test chart to the unit polydisk
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {F : Ultrafilter (Vec n)}

theorem Resolves.unit (h : Resolves) (hF : (F : Filter _) ≤ 𝓝 x)
    (A : Finset (Set (Vec n))) (ha : ∀ S ∈ A, ZerosAt S x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧ g 0 = x ∧
      (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0) ∧
      ∀ u ∈ Metric.ball 0 1, u ∈ torus k → ∀ T ∈ A, (g u ∈ T ↔ T ∈ F) := by
  obtain ⟨k,g,hg,h₀,hm,he⟩ := h.tests hF A ha
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
  let a := (r : ℂ)
  have ha' : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let p := fun t : Vec k => a • t
  let q := fun t : Vec k => a⁻¹ • t
  have hp (t : Vec k) (ht : t ∈ Metric.ball 0 1) : p t ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff,show p t = (r:ℂ) • t from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ht) hr
  have hq : Tendsto q (𝓝[torus k] 0) (𝓝[torus k] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(eventually_mem_nhdsWithin).mono fun u hu i => mul_ne_zero (inv_ne_zero ha') (hu i)⟩
    have he' : q 0 = 0 := smul_zero _
    have hq' : Tendsto q (𝓝[torus k] 0) (𝓝 (q 0)) :=
      ((show Continuous q by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [he'] at hq'
  have han (t) : AnalyticAt ℂ p t := analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_id i)
  refine ⟨k,g ∘ p,fun t ht => (hu (hp t ht)).1.comp (han t),
    by simp [p,h₀],hm.trans ?_,fun t ht hn => (hu (hp t ht)).2 (fun i => mul_ne_zero ha' (hn i))⟩
  intro U hU
  change ∀ᶠ t in 𝓝[torus k] 0, g t ∈ U
  filter_upwards [hq.eventually (show ∀ᶠ t in 𝓝[torus k] 0, g (p t) ∈ U from hU)] with t ht
  simpa [p,q,ha'] using ht

end ArcResolution
end
end ZilberPink.Coordinates
