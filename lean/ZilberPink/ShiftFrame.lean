import ZilberPink.FlatFlag

/-!
# Recentring a holomorphic filtration frame

A change between holomorphic frames adapted to the same filtration
preserves transversality. For a variation, transversality of the
translated plot therefore holds in the translated frame at every
nearby center.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {d r : ℕ} {a : Fin r → ℤ} {A B H : Vec d → Mat r}

/-- Entries of the change of frame below the filtration are zero
on the germ. Their derivatives vanish, so the new derivative
lowers the filtration by at most one step. -/
theorem HorizontalFrame.change_frame (ha : HorizontalFrame a H A)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (hf : ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧ ∀ p, step a (B t) p = step a (H t) p) :
    HorizontalFrame a H B := by
  refine ⟨hb, hf, ?_⟩
  let C := fun t => (A t)⁻¹ * B t
  have hc : ∀ i j, AnalyticAt ℂ (fun t => C t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame ha.analytic ha.flags.self_of_nhds.1) hb
  have hprod : B =ᶠ[𝓝 (0 : Vec d)] fun t => A t * C t := by
    filter_upwards [ha.flags] with t ht
    rw [show C t = (A t)⁻¹ * B t from rfl, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1), one_mul]
  have hz (i j : Fin r) (hij : a i < a j) :
      (fun t => C t i j) =ᶠ[𝓝 (0 : Vec d)] (fun _ => (0 : ℂ)) := by
    filter_upwards [ha.flags, hf] with t ht hs
    have hm := column_mem_step a (B t) j
    rw [hs.2, ← ht.2] at hm
    exact (mem_step_iff a (A t) (isUnit_iff_ne_zero.mpr ht.1) _ _).mp hm i hij.not_ge
  have hu := isUnit_iff_ne_zero.mpr ha.flags.self_of_nhds.1
  intro v j
  rw [hf.self_of_nhds.2, ← ha.flags.self_of_nhds.2]
  apply (mem_step_iff a (A 0) hu _ _).mpr
  intro i hi
  change ((A 0)⁻¹ * tangent B v) i j = 0
  have hd : tangent C v i j = 0 := by
    unfold tangent
    rw [(hz i j (by omega)).fderiv_eq]
    simp
  rw [tangent_congr_frame hprod v, tangent_mul_frame ha.analytic hc, mul_add, ← mul_assoc,
    Matrix.nonsing_inv_mul _ hu, one_mul, ← mul_assoc, Matrix.add_apply, hd, zero_add,
    Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a k < a j
  · have h : C 0 k j = 0 := (hz k j hk).self_of_nhds
    rw [h, mul_zero]
  · have h : ((A 0)⁻¹ * tangent A v) i k = 0 :=
      (mem_step_iff a (A 0) hu _ _).mp (ha.horizontal v k) i (by omega)
    rw [h, zero_mul]

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec d → X} {i : X}

/-- Every holomorphic frame adapted to the filtration along this
plot is horizontal. -/
theorem horizontalFrame_of_flags (hf : M.Plot f) (hi : f 0 ∈ V.patch i)
    (hb : ∀ j k, AnalyticAt ℂ (fun t => B t j k) 0)
    (he : ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧
      ∀ p, step V.label (B t) p = step V.label (V.H i (f t)) p) :
    HorizontalFrame V.label (V.H i ∘ f) B := by
  obtain ⟨A, ha⟩ := V.transversality i d f hf (hf.eventually_of_near (V.openPatch i _ hi))
  exact ha.change_frame hb he

/-- Translate both the plot and its frame, retaining the original
marking, at any sufficiently nearby parameter. -/
theorem eventually_horizontalFrame (hf : M.Plot f) (hi : f 0 ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    ∀ᶠ v in 𝓝 (0 : Vec d),
      HorizontalFrame V.label (V.H i ∘ fun t => f (v + t)) (fun t => B (v + t)) := by
  have ha : ∀ᶠ v in 𝓝 (0 : Vec d), ∀ j k, AnalyticAt ℂ (fun t => B t j k) v :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (hb.analytic j k).eventually_analyticAt
  filter_upwards [hf.eventually_plot, hf.eventually_of_near (V.openPatch i _ hi), ha,
    hb.flags.eventually_nhds] with v hp hv hB he
  have hs : AnalyticAt ℂ (fun t : Vec d => v + t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : Vec d => v + t) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero] using hs.continuousAt.tendsto
  exact V.horizontalFrame_of_flags hp (by simpa using hv)
    (fun j k => (hB j k).comp_of_eq hs (add_zero v)) (ht.eventually he)

end Variation
end ZilberPink.Coordinates
