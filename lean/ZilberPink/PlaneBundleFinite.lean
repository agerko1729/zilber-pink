import ZilberPink.PlaneBundleColumns

/-!
# Finiteness of the determinant zeros in a holomorphic bundle atlas
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ} {A : Atlas r} {F : ℂ → Mat r}

private theorem large_of_near {P : ℂ → Prop} (h : ∀ᶠ t : ℂ in 𝓝[≠] 0, P t⁻¹) :
    ∃ R : ℝ, ∀ t, R < ‖t‖ → P t := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ⁻¹,fun t ht => ?_⟩
  have hn := (inv_pos.mpr hδ).trans ht
  have he : t⁻¹ ∈ Metric.ball 0 δ := by
    rw [mem_ball_zero_iff,norm_inv]
    exact (inv_lt_comm₀ hn hδ).mpr ht
  simpa only [inv_inv] using hh he (inv_ne_zero (norm_pos_iff.mp hn))

namespace RegularMatrix

variable (h : A.RegularMatrix F) (hu : ∃ t, (F t).det ≠ 0)

include h in
private theorem local_choice (z : ℂ) :
    (∀ᶠ t in 𝓝 z, (F t).det = 0) ∨ ∀ᶠ t in 𝓝[≠] z, (F t).det ≠ 0 := by
  obtain ⟨i,hi⟩ := A.covers z
  have he : ∀ᶠ t in 𝓝 z, A.localDet F i t ≠ 0 ↔ (F t).det ≠ 0 :=
    Eventually.mono ((A.opened i).mem_nhds hi) fun _ ht => A.localDet_ne_iff _ ht
  rcases (h.det hi).eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · left
    filter_upwards [he,hz] with t he ht
    exact not_ne_iff.mp fun hh => he.mpr hh ht
  exact Or.inr ((hz.and (he.filter_mono nhdsWithin_le_nhds)).mono fun _ ht => ht.2.mp ht.1)

include h hu in
theorem isolated (z : ℂ) : ∀ᶠ t in 𝓝[≠] z, (F t).det ≠ 0 := by
  let S := {z | ∀ᶠ t in 𝓝 z, (F t).det = 0}
  have hzero (t : ℂ) (ht : t ∈ S) : (F t).det = 0 := by
    change ∀ᶠ u in 𝓝 t, (F u).det = 0 at ht
    exact ht.self_of_nhds
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hx => Eventually.eventually_nhds hx
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hg := eventually_nhdsWithin_iff.mp ((h.local_choice t).resolve_left ht)
    filter_upwards [hg] with u hu
    by_cases he : u = t
    · rwa [he]
    exact fun hx => hu he (hzero _ hx)
  apply (h.local_choice z).resolve_left
  intro hz
  have he : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨z,hz⟩
  obtain ⟨t,ht⟩ := hu
  exact ht (hzero t (he.ge (mem_univ t)))

include h hu in
theorem nonsingular_large : ∃ R : ℝ, ∀ t : ℂ, R < ‖t‖ → (F t).det ≠ 0 := by
  have hm : MeromorphicAt (fun t : ℂ => A.localDet F A.last t⁻¹) 0 := mero_det h.mero
  rcases hm.eventually_eq_zero_or_eventually_ne_zero with hv | hv
  · have he : ∀ᶠ t : ℂ in 𝓝[≠] 0, (F t⁻¹).det = 0 := by
      filter_upwards [hv,A.exterior_inv] with t ht hi
      exact not_ne_iff.mp fun hg => (A.localDet_ne_iff F hi).mpr hg ht
    obtain ⟨R,hR⟩ := large_of_near (P := fun t => (F t).det = 0) he
    obtain ⟨t,ht⟩ := (large_inv R).exists
    have hU : ∀ᶠ u in 𝓝 t⁻¹, R < ‖u‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds ht
    obtain ⟨u,hu',hu''⟩ := ((h.isolated hu t⁻¹).and (hU.filter_mono nhdsWithin_le_nhds)).exists
    exact (hu' (hR u hu'')).elim
  apply large_of_near
  filter_upwards [hv,A.exterior_inv] with t ht hi
  exact (A.localDet_ne_iff F hi).mp ht

include h hu in
theorem finite_zeros : {t | (F t).det = 0}.Finite := by
  obtain ⟨R,hR⟩ := h.nonsingular_large hu
  let U := fun t => {u | (F u).det = 0 → u = t}
  have ht (t : ℂ) : U t ∈ 𝓝 t := by
    filter_upwards [eventually_nhdsWithin_iff.mp (h.isolated hu t)] with u hu he
    exact not_ne_iff.mp fun hn => hu hn he
  obtain ⟨C,_,hc⟩ := (isCompact_closedBall (0:ℂ) R).elim_nhds_subcover U fun t _ => ht t
  apply C.finite_toSet.subset
  intro t he
  have hb : t ∈ Metric.closedBall 0 R := mem_closedBall_zero_iff.mpr (le_of_not_gt fun hn => hR t hn he)
  obtain ⟨u,hu,hu'⟩ := mem_iUnion₂.mp (hc hb)
  rwa [hu' he]

end RegularMatrix
end
end ZilberPink.Coordinates.PlaneBundle.Atlas
