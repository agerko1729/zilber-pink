import ZilberPink.ComparableEndsLevel

/-! # Boundedness from the vanishing of all infinitesimally rescaled limits -/

namespace ZilberPink.Coordinates.JointCusp

open Set Filter
open scoped Topology

variable {α : Type} {l : Ultrafilter α} {n : ℕ} {f : α → Vec n}

theorem limit_of_bounded {C : ℝ} (h : ∀ᶠ x in (l:Filter α), ‖f x‖ ≤ C) :
    ∃ v, Tendsto f (l:Filter α) (𝓝 v) := by
  have hu : Metric.closedBall 0 C ∈ l.map f :=
    (show ∀ᶠ x in (l:Filter α), f x ∈ Metric.closedBall 0 C from h.mono fun _ hv => mem_closedBall_zero_iff.mpr hv)
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0:Vec n) C).ultrafilter_le_nhds (l.map f) (le_principal_iff.mpr hu)
  exact ⟨v,hv⟩

theorem limit_of_rescaled
    (h : ∀ (s : α → ℝ), Tendsto s (l:Filter α) (𝓝 0) → ∀ v, Tendsto (fun x => s x • f x) (l:Filter α) (𝓝 v) → v = 0) :
    ∃ v, Tendsto f (l:Filter α) (𝓝 v) := by
  by_cases hb : ∃ C : ℝ, ∀ᶠ x in (l:Filter α), ‖f x‖ ≤ C
  · exact limit_of_bounded hb.choose_spec
  have ht : Tendsto (fun x => ‖f x‖) (l:Filter α) atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    have hh : ¬∀ᶠ x in (l:Filter α), ‖f x‖ ≤ C := fun h => hb ⟨C,h⟩
    exact (Ultrafilter.eventually_not.mpr hh).mono fun _ hu => le_of_not_ge hu
  let s := fun x => ‖f x‖⁻¹
  have hs : Tendsto s (l:Filter α) (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have he : ∀ᶠ x in (l:Filter α), ‖s x • f x‖ = 1 := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    simp [s,norm_smul,hx.ne']
  obtain ⟨v,hv⟩ := limit_of_bounded (he.mono fun _ hu => hu.le)
  rw [h s hs v hv] at hv
  have hu := tendsto_nhds_unique (hv.norm.congr' he) tendsto_const_nhds
  simp at hu

end ZilberPink.Coordinates.JointCusp
