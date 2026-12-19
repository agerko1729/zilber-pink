import ZilberPink.ResolutionLift

/-!
# Choosing one of the two coordinate charts for a ratio
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {X : Type} (F : Ultrafilter X) (f g : X → ℂ)

private theorem ratio_limit (h : ∀ᶠ x in (F : Filter X), ‖f x‖ ≤ ‖g x‖) :
    ∃ c, Tendsto (fun x => f x / g x) F (𝓝 c) ∧ ∀ᶠ x in (F : Filter X), g x * (f x / g x) = f x := by
  let r := fun x => f x / g x
  have hb : ∀ᶠ x in (F : Filter X), r x ∈ Metric.closedBall 0 1 ∧ g x * r x = f x := by
    filter_upwards [h] with x hx
    by_cases hz : g x = 0
    · have hf : f x = 0 := norm_le_zero_iff.mp (by simpa [hz] using hx)
      simp [hz,hf,r]
    refine ⟨mem_closedBall_zero_iff.mpr ?_,mul_div_cancel₀ _ hz⟩
    rw [show r x = f x / g x from rfl,norm_div]
    exact (div_le_one (norm_pos_iff.mpr hz)).mpr hx
  obtain ⟨c,_,hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (F.map r) (le_principal_iff.mpr (hb.mono fun _ h => h.1))
  exact ⟨c,hc,hb.mono fun _ h => h.2⟩

theorem ratio_cases :
    (∃ c, Tendsto (fun x => f x / g x) F (𝓝 c) ∧ ∀ᶠ x in (F : Filter X), g x * (f x / g x) = f x) ∨
    (Tendsto (fun x => g x / f x) F (𝓝 0) ∧ ∀ᶠ x in (F : Filter X), f x * (g x / f x) = g x) := by
  have h : ∀ᶠ x in (F : Filter X), ‖f x‖ ≤ ‖g x‖ ∨ ‖g x‖ ≤ ‖f x‖ := Eventually.of_forall fun _ => le_total _ _
  rcases Ultrafilter.eventually_or.mp h with h|h
  · exact .inl (ratio_limit F f g h)
  obtain ⟨c,hc,he⟩ := ratio_limit F g f h
  by_cases hz : c = 0
  · exact .inr ⟨hz ▸ hc,he⟩
  left
  refine ⟨c⁻¹,by simpa only [inv_div] using hc.inv₀ hz,?_⟩
  filter_upwards [hc.eventually_ne hz] with x hx
  exact mul_div_cancel₀ _ (fun h => hx (by rw [h,zero_div]))

end
end ZilberPink.ComplexGerms.Resolution
